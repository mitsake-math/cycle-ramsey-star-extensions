import A5AppQuadSevenT01
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t2014 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x65681 h b0 b4 b7 b16)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t2015 h r3 r5 r6 r7 r9 r11 r13 r15 b0 b1 b2 b4 b16
  · exact t2016 h r3 r5 r6 r7 r9 r11 r13 b0 b1 b2 b4 b15 b16
theorem t2013 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x132101 h b0 b2 b10 b17
theorem t2012 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  exact f1x1064978 h b1 b4 b14 b20
theorem t2011 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t2012 h r3 r5 r6 r8 r9 r11 r16 b0 b1 b2 b4 b7
  · exact t2013 h r3 r5 r6 r9 r11 r16 b0 b1 b2 b4 b7 b8
theorem t2010 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  exact f1x1064978 h b1 b4 b14 b20
theorem t2009 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118440 h r3 r5 r6 r7 r12 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  exact f1x1179668 h b2 b4 b17 b20
theorem t2008 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t2009 h r3 r5 r6 r7 r9 r11 r12 r16 b0 b1 b2 b4 b13
  · exact t2010 h r3 r5 r6 r7 r9 r11 r16 b0 b1 b2 b4 b12 b13
theorem t2007 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118440 h r3 r5 r6 r7 r12 r16 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x79016 h r3 r5 r7 r10 r12 r13 r16)
  exact f1x1049617 h b0 b4 b10 b20
theorem t2006 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  exact f1x147462 h b1 b2 b14 b17
theorem t2005 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t2006 h r3 r5 r6 r7 r8 r13 r16 b0 b1 b2 b4
  · exact t2007 h r3 r5 r6 r7 r13 r16 b0 b1 b2 b4 b8
theorem t2004 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t2005 h r3 r5 r6 r7 r13 r16 b0 b1 b2 b4
  · exact t2008 h r3 r5 r6 r7 r16 b0 b1 b2 b4 b13
theorem t2003 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t2004 h r3 r5 r6 r7 r16 b0 b1 b2 b4
  · exact t2011 h r3 r5 r6 r16 b0 b1 b2 b4 b7
end A5.App.FQuadSeven
