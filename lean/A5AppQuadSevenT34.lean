import A5AppQuadSevenT33
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1630 (r1:R 0 2) (r8:R 1 4) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1729 h b0 b6 b7 b9 b10)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1631 h r1 r6 r8 r16 b0 b7 b9 b10
  · exact t1636 h r1 r6 r8 b0 b7 b9 b10 b16
theorem t1629 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  exact f1x1180288 h b7 b9 b17 b20
theorem t1628 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x58644 h r2 r4 r8 r10 r13 r14 r15)
  exact f1x1065536 h b6 b9 b14 b20
theorem t1627 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73920 h b6 b7 b13 b16)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1628 h r1 r2 r4 r8 r10 r11 r13 r15 b0 b6 b7 b9 b16
  · exact t1629 h r1 r2 r4 r8 r10 r11 r13 b0 b6 b7 b9 b15 b16
theorem t1626 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1180288 h b7 b9 b17 b20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  exact f1x231552 h b7 b11 b15 b16 b17
theorem t1625 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x396562 h r1 r4 r8 r10 r11 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x402694 h r1 r2 r8 r10 r13 r17 r18)
  exact f1x10880 h b7 b9 b11 b13
theorem t1624 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1625 h r1 r2 r3 r4 r6 r8 r10 r17 r18 b0 b7 b9 b15 b16
  · exact t1626 h r1 r2 r3 r4 r6 r8 r10 r18 b0 b7 b9 b15 b16 b17
theorem t1623 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1180288 h b7 b9 b17 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x172400 h r4 r5 r6 r8 r13 r15 r17)
  exact f1x1384960 h b9 b13 b16 b18 b20
theorem t1622 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r20:R 5 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1090822 h r1 r2 r8 r10 r13 r15 r20)
  exact f1x10880 h b7 b9 b11 b13
theorem t1621 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1622 h r1 r2 r4 r6 r8 r10 r15 r20 b0 b7 b9 b16
  · exact t1623 h r1 r2 r4 r6 r8 r10 r15 b0 b7 b9 b16 b20
theorem t1620 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1621 h r1 r2 r4 r6 r8 r10 r15 b0 b7 b9 b16
  · exact t1624 h r1 r2 r4 r6 r8 r10 b0 b7 b9 b15 b16
theorem t1619 (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1620 h r1 r2 r4 r6 r8 r10 b0 b7 b9 b16
  · exact t1627 h r1 r2 r4 r8 r10 b0 b6 b7 b9 b16
end A5.App.FQuadSeven
