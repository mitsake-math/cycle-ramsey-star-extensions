import A5AppQuadSevenT114
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t658 (r0:R 0 1) (r5:R 0 6) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t659 h r0 r5 r6 r12 r16 b11 b14 b17
  · exact t666 h r0 r5 r12 r16 b6 b11 b14 b17
theorem t657 (r0:R 0 1) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t658 h r0 r5 r12 r16 b11 b14 b17
  · exact t669 h r0 r12 r16 b5 b11 b14 b17
theorem t656 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1064978 h b1 b4 b14 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t655 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x201816 h r3 r4 r6 r10 r12 r16 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1183960 h r3 r4 r6 r7 r12 r17 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1056802 h b1 b5 b13 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  exact f1x811008 h b13 b14 b18 b19
theorem t654 (r0:R 0 1) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x26690 h b1 b6 b11 b13 b14)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t655 h r0 r4 r6 r12 r16 r17 b1 b11 b13 b14
  · exact t656 h r0 r6 r12 r16 r17 b1 b4 b11 b13 b14
theorem t653 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1065536 h b6 b9 b14 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642627 h r0 r1 r7 r12 r16 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1446019 h r0 r1 r7 r12 r17 r18 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t652 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725507 h r0 r1 r9 r12 r16 r17 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1184518 h r1 r2 r8 r9 r12 r17 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x24624 h b4 b5 b13 b14)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  exact f1x1057856 h b6 b10 b13 b20
theorem t651 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t652 h r0 r1 r9 r12 r16 r17 b6 b11 b13 b14
  · exact t653 h r0 r1 r12 r16 r17 b6 b9 b11 b13 b14
theorem t650 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x811008 h b13 b14 b18 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x725507 h r0 r1 r9 r12 r16 r17 r19)
  exact f1x1319440 h b4 b9 b13 b18 b20
theorem t649 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b20:B 5 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x463875 h r0 r1 r10 r12 r16 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x24624 h b4 b5 b13 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  exact f1x1590304 h b5 b10 b14 b19 b20
theorem t648 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b20:B 5 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t649 h r0 r1 r6 r12 r16 r17 r18 b11 b13 b14 b20
  · exact t650 h r0 r1 r6 r12 r16 r17 b11 b13 b14 b18 b20
theorem t647 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (r20:R 5 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  exact f1x18468 h b2 b5 b11 b14
end A5.App.FQuadSeven
