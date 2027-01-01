import A5RegularSpectrum
namespace A5.Components
open TCount
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem qFour:ordinaryQ 4=41:=by
  rw [qStep];change 64-(1*ordinaryQ 0+(4*ordinaryQ 1+(6*ordinaryQ 2+(4*ordinaryQ 3+0))))=41
  rw [qZero,qOne,qTwo,qThree]
theorem h13:topNumber 13 4=30538:=by
  change 1*ordinaryQ 0+(13*ordinaryQ 1+(78*ordinaryQ 2+(286*ordinaryQ 3+(715*ordinaryQ 4+0))))=30538
  rw [qZero,qOne,qTwo,qThree,qFour]
def smallC:Nat→Nat|0=>0|1=>1|2=>1|3=>4|4=>38|5=>728|6=>26704|_=>0
theorem smallCOk(i:Nat)(hi:i≤6):ordinaryC i=smallC i:=by
  have cases:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [ordinaryC,scalar];rfl
  · exact cv1
  · exact cv2
  · exact cv3
  · exact cv4
  · exact cv5
  · exact cv6
theorem diffSame(f g:Nat→Int)(t i:Nat)(h:∀j,i≤j→j≤i+t→f j=g j):diffTable f t i=diffTable g t i:=by
  induction t generalizing i with
  | zero=>exact h i (by omega) (by omega)
  | succ t ih=>rw [diffTable,diffTable,ih i (fun j lo hi=>h j lo (by omega)),ih (i+1) (fun j lo hi=>h j (by omega) (by omega))]
def leafNumeral(n:Nat):Nat:=((smallC n:Int)-diffTable (fun j=>((n-j)^j*smallC (n-j):Nat)) n 0).toNat
theorem leafEval(n:Nat)(le:n≤6):leafNumber n=leafNumeral n:=by
  unfold leafNumber leafNumeral;rw [smallCOk n le];apply congrArg Int.toNat;apply congrArg (fun z=>(smallC n:Int)-z);apply diffSame
  intro j _ _;unfold fixedLeafNumber;rw [smallCOk (n-j) (by omega)]
theorem leafSix:leafNumber 6=14646:=by rw [leafEval 6 (by decide)];decide +kernel
theorem s13x5:let H:=finiteHost 13;countS (allGraphs H.all H.nd) (fun G=>InSlot H G 5)=68483844:=by
  let H:=finiteHost 13;have hs:H.all.length=13:=by simp [H,finiteHost]
  have z:=largeS0 H 4 (by decide);dsimp only at z ⊢
  apply z.trans;rw [hs];simp only [numberA,numberOutside,Nat.reduceAdd,leafSix,cv5,cv4];decide +kernel
theorem diagonal10Row:WholeRow 10 5 13 (ThreeBins 5 11475750 71606535 30538):=by
  apply rowByCounts (j:=79959594) (l:=3153229) (s:=68483844) (by decide) (by decide) (by decide +kernel) (by decide)
  · rw [bridgeNumber,bridgeEvalFive,cOrd13x5,bOrd13x5]
  · change rankG 13 0+(rankG 13 1+(rankG 13 2+(rankG 13 3+(rankG 13 4+0))))=3153229
    rw [cOrd13x0,cOrd13x1,cOrd13x2,cOrd13x3,cOrd13x4]
  · exact h13
  · exact s13x5
  · decide
  · decide
#print axioms diagonal10Row
end A5.Components
