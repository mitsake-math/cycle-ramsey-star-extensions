import A5Trace
import A5FreeTemplates
import A5IntervalSound
namespace A5.Interval
open ColourWords
variable {V:Type} [DecidableEq V]
def Six (G:Graph V)(a b c d e f:V):Prop:=[a,b,c,d,e,f].Nodup ∧ G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e f ∧ G f a
theorem sixIff (G:Graph V):Nonempty (Cycle G 6) ↔ ∃a b c d e f,Six G a b c d e f:=by
  constructor
  · rintro ⟨C⟩
    obtain ⟨a,ma⟩:=List.exists_mem_of_length_pos (l:=C.s) (by rw [C.len];decide)
    let v:=iterateStep C.next a
    obtain ⟨ret,nd,_⟩:=cycleTrace C ma
    have m(i:Nat):v i∈C.s:=by induction i with|zero=>exact ma|succ i ih=>exact C.inside _ ih
    have e(i:Nat):G (v i) (v (i+1)):=C.edge _ (m i)
    have list:(List.range 6).map v=[v 0,v 1,v 2,v 3,v 4,v 5]:=rfl
    rw [show ((List.range 6).map (iterateStep C.next a))=(List.range 6).map v from rfl,list] at nd
    have endp:v 6=v 0:=ret
    exact ⟨_,_,_,_,_,_,nd,e 0,e 1,e 2,e 3,e 4,endp ▸ e 5⟩
  · rintro ⟨a,b,c,d,e,f,nd,ab,bc,cd,de,ef,fa⟩;exact closeChain (a:=a) (l:=[b,c,d,e,f]) nd rfl (by decide) ⟨ab,bc,cd,de,ef,fa⟩
def canonicalB (b:Bool):Hue:=if b then .red else .blue
def plainRed (l:List (V×V))(b:List Bool):Graph V:=fromRed l (b.map canonicalB)
def plainBlue (l:List (V×V))(b:List Bool):Graph V:=fromBlue l (b.map canonicalB)
def ordinaryOK (l:List (V×V))(b:List Bool):Prop:=¬Nonempty (Cycle (plainRed l b) 6) ∧ ¬Nonempty (Cycle (plainBlue l b) 6)
theorem mapHue {u v:V}(f:Hue→Hue)(l:List (V×V))(c:List Hue):
    readHue u v l (c.map f)=(readHue u v l c).map f:=by
  induction l generalizing c with
  | nil=>cases c <;> rfl
  | cons e l ih=>cases c with|nil=>rfl|cons h c=>simp only [List.map_cons,readStep];by_cases k:hit u v e <;> simp [k,ih]
theorem endpoints {u v:V}(l:List (V×V))(c:List Hue):
    (plainRed l (c.map low) u v → fromRed l c u v) ∧
    (plainBlue l (c.map low) u v ↔ fromBlue l c u v) ∧
    (plainRed l (c.map high) u v ↔ fromRed l c u v) ∧
    (plainBlue l (c.map high) u v → fromBlue l c u v):=by
  simp only [plainRed,plainBlue,fromRed,fromBlue,List.map_map,mapHue]
  cases readHue u v l c with|none=>simp [Red,Blue]|some z=>cases z <;> simp [canonicalB,low,high,Red,Blue,Function.comp_def]
omit [DecidableEq V] in
theorem graphMono {G D:Graph V}(h:∀x y,G x y→D x y){n:Nat}(c:Cycle G n):Nonempty (Cycle D n):=⟨{c with edge:=fun x mx=>h _ _ (c.edge x mx)}⟩
theorem endpointsSafe (l:List (V×V))(c:List Hue):
    (¬Nonempty (Cycle (fromRed l c) 6) ∧ ¬Nonempty (Cycle (fromBlue l c) 6)) ↔ ordinaryOK l (c.map low) ∧ ordinaryOK l (c.map high):=by
  constructor
  · rintro ⟨r,b⟩
    exact ⟨⟨fun ⟨C⟩=>r (graphMono (fun _ _=>(endpoints l c).1) C),fun ⟨C⟩=>b (graphMono (fun _ _=>(endpoints l c).2.1.mp) C)⟩,
      ⟨fun ⟨C⟩=>r (graphMono (fun _ _=>(endpoints l c).2.2.1.mp) C),fun ⟨C⟩=>b (graphMono (fun _ _=>(endpoints l c).2.2.2) C)⟩⟩
  · rintro ⟨L,H⟩;exact ⟨fun ⟨C⟩=>H.1 (graphMono (fun _ _=>(endpoints l c).2.2.1.mpr) C),fun ⟨C⟩=>L.2 (graphMono (fun _ _=>(endpoints l c).2.1.mpr) C)⟩
#print axioms sixIff
#print axioms endpointsSafe
end A5.Interval
