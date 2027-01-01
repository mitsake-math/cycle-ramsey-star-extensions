import A5TripRows00
import A5TripRows01
import A5TripRows02
import A5TripRows03
import A5TripRows04
import A5TripRows05
import A5TripRows06
import A5TripRows10
import A5TripRows11
import A5TripRows12
import A5TripRows13
import A5TripRows14
import A5TripRows15
import A5TripRows16
import A5TripRows20
import A5TripRows21
import A5TripRows22
import A5TripRows23
import A5TripRows24
import A5TripRows25
import A5TripRows26
import A5TripRows30
import A5TripRows31
import A5TripRows32
import A5TripRows33
import A5TripRows34
import A5TripRows35
import A5TripRows36
import A5TripRows40
import A5TripRows41
import A5TripRows42
import A5TripRows43
import A5TripRows44
import A5TripRows45
import A5TripRows46
import A5TripRows50
import A5TripRows51
import A5TripRows52
import A5TripRows53
import A5TripRows54
import A5TripRows55
import A5TripRows56
import A5TripRows60
import A5TripRows61
import A5TripRows62
import A5TripRows63
import A5TripRows64
import A5TripRows65
import A5TripRows66
namespace A5.Interval.Seven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem split7(v:Fin 7):v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6:=by revert v;decide
private theorem ct0_0(c:Fin 7):trip 0 0 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr0_0_0
  · exact tr0_0_1
  · exact tr0_0_2
  · exact tr0_0_3
  · exact tr0_0_4
  · exact tr0_0_5
  · exact tr0_0_6
private theorem ct0_1(c:Fin 7):trip 0 1 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr0_1_0
  · exact tr0_1_1
  · exact tr0_1_2
  · exact tr0_1_3
  · exact tr0_1_4
  · exact tr0_1_5
  · exact tr0_1_6
private theorem ct0_2(c:Fin 7):trip 0 2 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr0_2_0
  · exact tr0_2_1
  · exact tr0_2_2
  · exact tr0_2_3
  · exact tr0_2_4
  · exact tr0_2_5
  · exact tr0_2_6
private theorem ct0_3(c:Fin 7):trip 0 3 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr0_3_0
  · exact tr0_3_1
  · exact tr0_3_2
  · exact tr0_3_3
  · exact tr0_3_4
  · exact tr0_3_5
  · exact tr0_3_6
private theorem ct0_4(c:Fin 7):trip 0 4 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr0_4_0
  · exact tr0_4_1
  · exact tr0_4_2
  · exact tr0_4_3
  · exact tr0_4_4
  · exact tr0_4_5
  · exact tr0_4_6
private theorem ct0_5(c:Fin 7):trip 0 5 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr0_5_0
  · exact tr0_5_1
  · exact tr0_5_2
  · exact tr0_5_3
  · exact tr0_5_4
  · exact tr0_5_5
  · exact tr0_5_6
private theorem ct0_6(c:Fin 7):trip 0 6 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr0_6_0
  · exact tr0_6_1
  · exact tr0_6_2
  · exact tr0_6_3
  · exact tr0_6_4
  · exact tr0_6_5
  · exact tr0_6_6
private theorem ct1_0(c:Fin 7):trip 1 0 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr1_0_0
  · exact tr1_0_1
  · exact tr1_0_2
  · exact tr1_0_3
  · exact tr1_0_4
  · exact tr1_0_5
  · exact tr1_0_6
private theorem ct1_1(c:Fin 7):trip 1 1 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr1_1_0
  · exact tr1_1_1
  · exact tr1_1_2
  · exact tr1_1_3
  · exact tr1_1_4
  · exact tr1_1_5
  · exact tr1_1_6
private theorem ct1_2(c:Fin 7):trip 1 2 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr1_2_0
  · exact tr1_2_1
  · exact tr1_2_2
  · exact tr1_2_3
  · exact tr1_2_4
  · exact tr1_2_5
  · exact tr1_2_6
private theorem ct1_3(c:Fin 7):trip 1 3 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr1_3_0
  · exact tr1_3_1
  · exact tr1_3_2
  · exact tr1_3_3
  · exact tr1_3_4
  · exact tr1_3_5
  · exact tr1_3_6
private theorem ct1_4(c:Fin 7):trip 1 4 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr1_4_0
  · exact tr1_4_1
  · exact tr1_4_2
  · exact tr1_4_3
  · exact tr1_4_4
  · exact tr1_4_5
  · exact tr1_4_6
private theorem ct1_5(c:Fin 7):trip 1 5 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr1_5_0
  · exact tr1_5_1
  · exact tr1_5_2
  · exact tr1_5_3
  · exact tr1_5_4
  · exact tr1_5_5
  · exact tr1_5_6
private theorem ct1_6(c:Fin 7):trip 1 6 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr1_6_0
  · exact tr1_6_1
  · exact tr1_6_2
  · exact tr1_6_3
  · exact tr1_6_4
  · exact tr1_6_5
  · exact tr1_6_6
private theorem ct2_0(c:Fin 7):trip 2 0 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr2_0_0
  · exact tr2_0_1
  · exact tr2_0_2
  · exact tr2_0_3
  · exact tr2_0_4
  · exact tr2_0_5
  · exact tr2_0_6
private theorem ct2_1(c:Fin 7):trip 2 1 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr2_1_0
  · exact tr2_1_1
  · exact tr2_1_2
  · exact tr2_1_3
  · exact tr2_1_4
  · exact tr2_1_5
  · exact tr2_1_6
private theorem ct2_2(c:Fin 7):trip 2 2 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr2_2_0
  · exact tr2_2_1
  · exact tr2_2_2
  · exact tr2_2_3
  · exact tr2_2_4
  · exact tr2_2_5
  · exact tr2_2_6
private theorem ct2_3(c:Fin 7):trip 2 3 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr2_3_0
  · exact tr2_3_1
  · exact tr2_3_2
  · exact tr2_3_3
  · exact tr2_3_4
  · exact tr2_3_5
  · exact tr2_3_6
private theorem ct2_4(c:Fin 7):trip 2 4 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr2_4_0
  · exact tr2_4_1
  · exact tr2_4_2
  · exact tr2_4_3
  · exact tr2_4_4
  · exact tr2_4_5
  · exact tr2_4_6
private theorem ct2_5(c:Fin 7):trip 2 5 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr2_5_0
  · exact tr2_5_1
  · exact tr2_5_2
  · exact tr2_5_3
  · exact tr2_5_4
  · exact tr2_5_5
  · exact tr2_5_6
private theorem ct2_6(c:Fin 7):trip 2 6 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr2_6_0
  · exact tr2_6_1
  · exact tr2_6_2
  · exact tr2_6_3
  · exact tr2_6_4
  · exact tr2_6_5
  · exact tr2_6_6
private theorem ct3_0(c:Fin 7):trip 3 0 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr3_0_0
  · exact tr3_0_1
  · exact tr3_0_2
  · exact tr3_0_3
  · exact tr3_0_4
  · exact tr3_0_5
  · exact tr3_0_6
private theorem ct3_1(c:Fin 7):trip 3 1 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr3_1_0
  · exact tr3_1_1
  · exact tr3_1_2
  · exact tr3_1_3
  · exact tr3_1_4
  · exact tr3_1_5
  · exact tr3_1_6
private theorem ct3_2(c:Fin 7):trip 3 2 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr3_2_0
  · exact tr3_2_1
  · exact tr3_2_2
  · exact tr3_2_3
  · exact tr3_2_4
  · exact tr3_2_5
  · exact tr3_2_6
private theorem ct3_3(c:Fin 7):trip 3 3 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr3_3_0
  · exact tr3_3_1
  · exact tr3_3_2
  · exact tr3_3_3
  · exact tr3_3_4
  · exact tr3_3_5
  · exact tr3_3_6
private theorem ct3_4(c:Fin 7):trip 3 4 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr3_4_0
  · exact tr3_4_1
  · exact tr3_4_2
  · exact tr3_4_3
  · exact tr3_4_4
  · exact tr3_4_5
  · exact tr3_4_6
private theorem ct3_5(c:Fin 7):trip 3 5 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr3_5_0
  · exact tr3_5_1
  · exact tr3_5_2
  · exact tr3_5_3
  · exact tr3_5_4
  · exact tr3_5_5
  · exact tr3_5_6
private theorem ct3_6(c:Fin 7):trip 3 6 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr3_6_0
  · exact tr3_6_1
  · exact tr3_6_2
  · exact tr3_6_3
  · exact tr3_6_4
  · exact tr3_6_5
  · exact tr3_6_6
private theorem ct4_0(c:Fin 7):trip 4 0 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr4_0_0
  · exact tr4_0_1
  · exact tr4_0_2
  · exact tr4_0_3
  · exact tr4_0_4
  · exact tr4_0_5
  · exact tr4_0_6
private theorem ct4_1(c:Fin 7):trip 4 1 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr4_1_0
  · exact tr4_1_1
  · exact tr4_1_2
  · exact tr4_1_3
  · exact tr4_1_4
  · exact tr4_1_5
  · exact tr4_1_6
private theorem ct4_2(c:Fin 7):trip 4 2 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr4_2_0
  · exact tr4_2_1
  · exact tr4_2_2
  · exact tr4_2_3
  · exact tr4_2_4
  · exact tr4_2_5
  · exact tr4_2_6
private theorem ct4_3(c:Fin 7):trip 4 3 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr4_3_0
  · exact tr4_3_1
  · exact tr4_3_2
  · exact tr4_3_3
  · exact tr4_3_4
  · exact tr4_3_5
  · exact tr4_3_6
private theorem ct4_4(c:Fin 7):trip 4 4 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr4_4_0
  · exact tr4_4_1
  · exact tr4_4_2
  · exact tr4_4_3
  · exact tr4_4_4
  · exact tr4_4_5
  · exact tr4_4_6
private theorem ct4_5(c:Fin 7):trip 4 5 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr4_5_0
  · exact tr4_5_1
  · exact tr4_5_2
  · exact tr4_5_3
  · exact tr4_5_4
  · exact tr4_5_5
  · exact tr4_5_6
private theorem ct4_6(c:Fin 7):trip 4 6 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr4_6_0
  · exact tr4_6_1
  · exact tr4_6_2
  · exact tr4_6_3
  · exact tr4_6_4
  · exact tr4_6_5
  · exact tr4_6_6
private theorem ct5_0(c:Fin 7):trip 5 0 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr5_0_0
  · exact tr5_0_1
  · exact tr5_0_2
  · exact tr5_0_3
  · exact tr5_0_4
  · exact tr5_0_5
  · exact tr5_0_6
private theorem ct5_1(c:Fin 7):trip 5 1 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr5_1_0
  · exact tr5_1_1
  · exact tr5_1_2
  · exact tr5_1_3
  · exact tr5_1_4
  · exact tr5_1_5
  · exact tr5_1_6
private theorem ct5_2(c:Fin 7):trip 5 2 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr5_2_0
  · exact tr5_2_1
  · exact tr5_2_2
  · exact tr5_2_3
  · exact tr5_2_4
  · exact tr5_2_5
  · exact tr5_2_6
private theorem ct5_3(c:Fin 7):trip 5 3 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr5_3_0
  · exact tr5_3_1
  · exact tr5_3_2
  · exact tr5_3_3
  · exact tr5_3_4
  · exact tr5_3_5
  · exact tr5_3_6
private theorem ct5_4(c:Fin 7):trip 5 4 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr5_4_0
  · exact tr5_4_1
  · exact tr5_4_2
  · exact tr5_4_3
  · exact tr5_4_4
  · exact tr5_4_5
  · exact tr5_4_6
private theorem ct5_5(c:Fin 7):trip 5 5 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr5_5_0
  · exact tr5_5_1
  · exact tr5_5_2
  · exact tr5_5_3
  · exact tr5_5_4
  · exact tr5_5_5
  · exact tr5_5_6
private theorem ct5_6(c:Fin 7):trip 5 6 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr5_6_0
  · exact tr5_6_1
  · exact tr5_6_2
  · exact tr5_6_3
  · exact tr5_6_4
  · exact tr5_6_5
  · exact tr5_6_6
private theorem ct6_0(c:Fin 7):trip 6 0 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr6_0_0
  · exact tr6_0_1
  · exact tr6_0_2
  · exact tr6_0_3
  · exact tr6_0_4
  · exact tr6_0_5
  · exact tr6_0_6
private theorem ct6_1(c:Fin 7):trip 6 1 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr6_1_0
  · exact tr6_1_1
  · exact tr6_1_2
  · exact tr6_1_3
  · exact tr6_1_4
  · exact tr6_1_5
  · exact tr6_1_6
private theorem ct6_2(c:Fin 7):trip 6 2 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr6_2_0
  · exact tr6_2_1
  · exact tr6_2_2
  · exact tr6_2_3
  · exact tr6_2_4
  · exact tr6_2_5
  · exact tr6_2_6
private theorem ct6_3(c:Fin 7):trip 6 3 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr6_3_0
  · exact tr6_3_1
  · exact tr6_3_2
  · exact tr6_3_3
  · exact tr6_3_4
  · exact tr6_3_5
  · exact tr6_3_6
private theorem ct6_4(c:Fin 7):trip 6 4 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr6_4_0
  · exact tr6_4_1
  · exact tr6_4_2
  · exact tr6_4_3
  · exact tr6_4_4
  · exact tr6_4_5
  · exact tr6_4_6
private theorem ct6_5(c:Fin 7):trip 6 5 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr6_5_0
  · exact tr6_5_1
  · exact tr6_5_2
  · exact tr6_5_3
  · exact tr6_5_4
  · exact tr6_5_5
  · exact tr6_5_6
private theorem ct6_6(c:Fin 7):trip 6 6 c=true:=by
  rcases split7 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tr6_6_0
  · exact tr6_6_1
  · exact tr6_6_2
  · exact tr6_6_3
  · exact tr6_6_4
  · exact tr6_6_5
  · exact tr6_6_6
theorem represent (h:Hex)(nd:(vertices h).Nodup):stamp (slots (chosen h))=stamp (slots h):=by
  apply fastRep h nd;obtain ⟨a,b,c,d,e,f⟩:=h;apply byTrip _ _ _ _ _ _ nd;rcases split7 a with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases split7 b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ct0_0 c
    · exact ct0_1 c
    · exact ct0_2 c
    · exact ct0_3 c
    · exact ct0_4 c
    · exact ct0_5 c
    · exact ct0_6 c
  · rcases split7 b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ct1_0 c
    · exact ct1_1 c
    · exact ct1_2 c
    · exact ct1_3 c
    · exact ct1_4 c
    · exact ct1_5 c
    · exact ct1_6 c
  · rcases split7 b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ct2_0 c
    · exact ct2_1 c
    · exact ct2_2 c
    · exact ct2_3 c
    · exact ct2_4 c
    · exact ct2_5 c
    · exact ct2_6 c
  · rcases split7 b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ct3_0 c
    · exact ct3_1 c
    · exact ct3_2 c
    · exact ct3_3 c
    · exact ct3_4 c
    · exact ct3_5 c
    · exact ct3_6 c
  · rcases split7 b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ct4_0 c
    · exact ct4_1 c
    · exact ct4_2 c
    · exact ct4_3 c
    · exact ct4_4 c
    · exact ct4_5 c
    · exact ct4_6 c
  · rcases split7 b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ct5_0 c
    · exact ct5_1 c
    · exact ct5_2 c
    · exact ct5_3 c
    · exact ct5_4 c
    · exact ct5_5 c
    · exact ct5_6 c
  · rcases split7 b with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ct6_0 c
    · exact ct6_1 c
    · exact ct6_2 c
    · exact ct6_3 c
    · exact ct6_4 c
    · exact ct6_5 c
    · exact ct6_6 c
#print axioms represent
end A5.Interval.Seven
