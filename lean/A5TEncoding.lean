import A5PartitionDisjoint
namespace A5.TCount
variable {V:Type} [DecidableEq V]
structure Mark (V:Type) where
  u:V
  x:V
  wild:Bool
  deriving DecidableEq
def OK {q m:Nat} (p:Split V q m):Option (Mark V)→Prop
  | none=>True
  | some e=>e.u∈p.u ∧ e.x∈p.x
def on (e:Option (Mark V)) (x y:V):Prop:=∃a,e=some a ∧ Pair a.u a.x x y
def isWild (e:Option (Mark V)) (x y:V):Prop:=∃a,e=some a ∧ a.wild=true ∧ Pair a.u a.x x y
def blue {q m:Nat} (p:Split V q m) (e:Option (Mark V)) (x y:V):Prop:=
  x≠y ∧ ((x∈p.u ↔ y∈p.u) ∨ on e x y)
def red {q m:Nat} (p:Split V q m) (e:Option (Mark V)) (x y:V):Prop:=
  ¬(x∈p.u ↔ y∈p.u) ∧ (¬on e x y ∨ isWild e x y)
def compatible {q m:Nat} (p:Split V q m) (e:Option (Mark V)) (R B:Graph V):Prop:=
  (∀x y,R x y ↔ red p e x y) ∧ (∀x y,B x y ↔ blue p e x y)
omit [DecidableEq V] in
theorem onCross {q m:Nat} {p:Split V q m} {e:Option (Mark V)} (ok:OK p e) {x y:V}
    (mx:x∈p.u) (my:y∈p.x):
    on e x y ↔ ∃b:Bool,e=some ⟨x,y,b⟩:=by
  constructor
  · rintro ⟨a,rfl,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨h1,h2⟩
    · exact ⟨a.wild,rfl⟩
    · exact False.elim ((p.mem _).mp my (h2 ▸ ok.1))
  · rintro ⟨b,rfl⟩;exact ⟨_,rfl,.inl ⟨rfl,rfl⟩⟩
omit [DecidableEq V] in
theorem wildCross {q m:Nat} {p:Split V q m} {e:Option (Mark V)} (ok:OK p e) {x y:V}
    (_mx:x∈p.u) (my:y∈p.x):isWild e x y ↔ e=some ⟨x,y,true⟩:=by
  constructor
  · rintro ⟨a,rfl,w,h⟩;cases a with | mk u v b=>
      cases b <;> simp only [Bool.false_eq_true] at w
      rcases h with ⟨rfl,rfl⟩|⟨h1,h2⟩
      · rfl
      · exact False.elim ((p.mem _).mp my (h2 ▸ ok.1))
  · rintro rfl;exact ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
omit [DecidableEq V] in
theorem blueMarked {q m:Nat} {p:Split V q m} {e:Option (Mark V)} (ok:OK p e) {x y:V}
    (mx:x∈p.u) (my:y∈p.x):blue p e x y ↔ ∃b:Bool,e=some ⟨x,y,b⟩:=by
  have ny: y∉p.u:=(p.mem _).mp my
  have ne:x≠y:=fun h=>ny (h ▸ mx)
  simp [blue,mx,ny,ne,onCross ok mx my]
omit [DecidableEq V] in
theorem redMarked {q m:Nat} {p:Split V q m} {e:Option (Mark V)} (ok:OK p e) {x y:V}
    (mx:x∈p.u) (my:y∈p.x) (has:∃b:Bool,e=some ⟨x,y,b⟩):
    red p e x y ↔ e=some ⟨x,y,true⟩:=by
  have ny:y∉p.u:=(p.mem _).mp my
  simp [red,mx,ny,(onCross ok mx my).mpr has,wildCross ok mx my]
omit [DecidableEq V] in
theorem sameEncoding {q m:Nat} (p:Split V q m) {R B:Graph V} {a b:Option (Mark V)}
    (oa:OK p a) (ob:OK p b) (ca:compatible p a R B) (cb:compatible p b R B):a=b:=by
  classical
  have matchSome {x y:V} {w:Bool} (mx:x∈p.u) (my:y∈p.x) (ae:a=some ⟨x,y,w⟩):
      b=some ⟨x,y,w⟩:=by
    have ba:blue p a x y:=(blueMarked oa mx my).mpr ⟨w,ae⟩
    obtain ⟨wb,eb⟩:=(blueMarked ob mx my).mp ((cb.2 x y).mp ((ca.2 _ _).mpr ba))
    have iff: (a=some ⟨x,y,true⟩) ↔ (b=some ⟨x,y,true⟩):=((redMarked oa mx my ⟨w,ae⟩).symm.trans (ca.1 _ _).symm).trans ((cb.1 _ _).trans (redMarked ob mx my ⟨wb,eb⟩))
    cases w <;> cases wb <;> simp_all
  cases a with
  | some a=>exact (matchSome oa.1 oa.2 rfl).symm
  | none=>
    cases b with
    | none=>rfl
    | some b=>
      have bl:blue p (some b) b.u b.x:=(blueMarked ob ob.1 ob.2).mpr ⟨_,rfl⟩
      obtain ⟨_,e⟩:=(blueMarked oa ob.1 ob.2).mp ((ca.2 _ _).mp ((cb.2 _ _).mpr bl))
      contradiction
end A5.TCount

