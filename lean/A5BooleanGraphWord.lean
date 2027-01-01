import A5LoopCatalog
import A5SixWordCycles
namespace A5.Interval.Seven
open ColourWords
variable {V:Type} [DecidableEq V]
def seek (x y:V):List (V×V)→Option Nat
  | []=>none
  | e::l=>if hit x y e then some 0 else (seek x y l).map (·+1)
theorem readVia (x y:V)(l:List (V×V))(c:List Hue):readHue x y l c=(seek x y l).bind (fun i=>c[i]?):=by
  induction l generalizing c with
  | nil=>cases c <;> rfl
  | cons e l ih=>
    cases c with
    | nil=>cases q:seek x y (e::l) <;> simp [readHue]
    | cons v c=>
      rw [readStep];unfold seek;by_cases m:hit x y e
      · simp [m]
      · rw [if_neg m,if_neg m,ih];cases seek x y l <;> rfl
abbrev V7:=Fin 7
def labels:List V7:=List.finRange 7
def pairs:=edges labels
theorem seekEdge:∀x y:V7,x≠y→seek x y pairs=some (edgeNo x y):=by decide +kernel
theorem posEdge:∀x y:V7,x≠y→edgeNo x y<21:=by decide +kernel
def graphAt (c:Bool)(b:List Bool):Graph V7:=if c then plainRed pairs b else plainBlue pairs b
theorem edgeBit (word:List Bool)(len:word.length=21)(colour:Bool){x y:V7}(ne:x≠y):
    graphAt colour word x y ↔ word[edgeNo x y]?.getD false=colour:=by
  have le:edgeNo x y<word.length:=len ▸ posEdge x y ne
  have h:=readVia x y pairs (word.map canonicalB);rw [seekEdge _ _ ne] at h
  change readHue x y pairs (word.map canonicalB)=(word.map canonicalB)[edgeNo x y]? at h
  rw [List.getElem?_map,List.getElem?_eq_getElem le] at h
  cases colour <;> simp only [graphAt,Bool.false_eq_true,if_false,if_true,plainBlue,plainRed,fromBlue,fromRed,h,List.getElem?_eq_getElem le,Option.getD_some]
  all_goals cases word[edgeNo x y] <;> simp [canonicalB,Blue,Red]
def hexEdges (G:Graph V7):Hex→Prop
  | (a,b,c,d,e,f)=>G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e f ∧ G f a
theorem slotsMono (word:List Bool)(len:word.length=21)(col:Bool)(h:Hex)(nd:(vertices h).Nodup):
    monoBits word col (slots h)=true ↔ hexEdges (graphAt col word) h:=by
  obtain ⟨a,b,c,d,e,f⟩:=h
  simp [vertices,List.nodup_cons] at nd
  have ab:a≠b:=nd.1.1
  have bc:b≠c:=nd.2.1.1
  have cd:c≠d:=nd.2.2.1.1
  have de:d≠e:=nd.2.2.2.1.1
  have ef:e≠f:=nd.2.2.2.2
  have fa:f≠a:=by intro eq;subst f; simp_all
  simp only [slots,monoBits,hexEdges,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,beq_iff_eq,edgeBit word len col ab,edgeBit word len col bc,edgeBit word len col cd,edgeBit word len col de,edgeBit word len col ef,edgeBit word len col fa]
theorem hexWitness (G:Graph V7):Nonempty (Cycle G 6) ↔ ∃h:Hex,(vertices h).Nodup ∧ hexEdges G h:=by
  rw [sixIff];constructor
  · rintro ⟨a,b,c,d,e,f,nd,cs⟩;exact ⟨(a,b,c,d,e,f),nd,cs⟩
  · rintro ⟨⟨a,b,c,d,e,f⟩,nd,cs⟩;exact ⟨a,b,c,d,e,f,nd,cs⟩
#print axioms edgeBit
#print axioms hexWitness
end A5.Interval.Seven
