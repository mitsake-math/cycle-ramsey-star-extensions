import A5FixedSector
namespace A5.Components
open ColourWords CrossRows
variable {V:Type} [DecidableEq V]
def Apart (r u:List V):Prop:=∀x,x∈r→x∉u
def combined (r u:List V)(c e:Graph V)(g:V→V→Hue)(ok:Hue→Prop)(x y:V):Prop :=
  c x y ∨ e x y ∨ (x∈u ∧ y∈r ∧ ok (g x y)) ∨ (y∈u ∧ x∈r ∧ ok (g y x))
omit [DecidableEq V] in
theorem combinedSimple {r u:List V}(a:Apart r u){c e:Graph V}(sc:Simple c)(se:Simple e)(g:V→V→Hue)(ok:Hue→Prop):Simple (combined r u c e g ok):=by
  constructor
  · intro x h;rcases h with c|e|z|z;exact sc.1 _ c;exact se.1 _ e;exact a _ z.2.1 z.1;exact a _ z.2.1 z.1
  · intro x y h;rcases h with c|e|z|z;exact .inl (sc.2 _ _ c);exact .inr (.inl (se.2 _ _ e));exact .inr (.inr (.inr z));exact .inr (.inr (.inl z))
omit [DecidableEq V] in
theorem combinedLocal {r u:List V}{c e:Graph V}(cl:∀x y,c x y→x∈r ∧ y∈r)(el:∀x y,e x y→x∈u ∧ y∈u)
    (g:V→V→Hue)(ok:Hue→Prop){x y:V}(h:combined r u c e g ok x y):x∈r++u ∧ y∈r++u:=by
  simp only [List.mem_append];rcases h with h|h|h|h
  · exact ⟨.inl (cl _ _ h).1,.inl (cl _ _ h).2⟩
  · exact ⟨.inr (el _ _ h).1,.inr (el _ _ h).2⟩
  · exact ⟨.inr h.1,.inl h.2.1⟩
  · exact ⟨.inl h.2.1,.inr h.1⟩
def fullTemplate {r u:List V}(a:Apart r u)(p:Fixed r u):Tmpl (r++u) where
  red:=combined r u p.1.red p.2.t.red p.2.g (·≠.blue)
  blue:=combined r u p.1.blue p.2.t.blue p.2.g (·≠.red)
  sr:=combinedSimple a p.1.sr p.2.t.sr _ _
  sb:=combinedSimple a p.1.sb p.2.t.sb _ _
  lr _ _:=combinedLocal p.1.lr p.2.t.lr _ _
  lb _ _:=combinedLocal p.1.lb p.2.t.lb _ _
  covers x y mx my ne:=by
    rcases List.mem_append.mp mx with xr|xu <;> rcases List.mem_append.mp my with yr|yu
    · rcases p.1.covers x y xr yr ne with h|h;exact .inl (.inl h);exact .inr (.inl h)
    · by_cases h:p.2.g y x=.blue
      · exact .inr (.inr (.inr (.inr ⟨yu,xr,by rw [h];decide⟩)))
      · exact .inl (.inr (.inr (.inr ⟨yu,xr,h⟩)))
    · by_cases h:p.2.g x y=.blue
      · exact .inr (.inr (.inr (.inl ⟨xu,yr,by rw [h];decide⟩)))
      · exact .inl (.inr (.inr (.inl ⟨xu,yr,h⟩)))
    · rcases p.2.t.covers x y xu yu ne with h|h;exact .inl (.inr (.inl h));exact .inr (.inr (.inl h))
omit [DecidableEq V] in
theorem readCore {r u:List V}(a:Apart r u){c e:Graph V}(el:∀x y,e x y→x∈u ∧ y∈u)
    (g:V→V→Hue)(ok:Hue→Prop){x y:V}(mx:x∈r)(my:y∈r):combined r u c e g ok x y ↔ c x y:=by
  unfold combined;simp [a x mx,a y my,show ¬e x y from fun h=>a x mx (el _ _ h).1]
omit [DecidableEq V] in
theorem readSide {r u:List V}(a:Apart r u){c e:Graph V}(cl:∀x y,c x y→x∈r ∧ y∈r)
    (g:V→V→Hue)(ok:Hue→Prop){x y:V}(mx:x∈u)(my:y∈u):combined r u c e g ok x y ↔ e x y:=by
  unfold combined;simp [show x∉r from fun h=>a x h mx,show y∉r from fun h=>a y h my,show ¬c x y from fun h=>a x (cl _ _ h).1 mx]
omit [DecidableEq V] in
theorem readCross {r u:List V}(a:Apart r u){c e:Graph V}(cl:∀x y,c x y→x∈r ∧ y∈r)(el:∀x y,e x y→x∈u ∧ y∈u)
    (g:V→V→Hue)(ok:Hue→Prop){x y:V}(mx:x∈u)(my:y∈r):combined r u c e g ok x y ↔ ok (g x y):=by
  unfold combined;simp [mx,my,a y my,show ¬c x y from fun h=>a x (cl _ _ h).1 mx,show ¬e x y from fun h=>a y my (el _ _ h).2]
noncomputable def colourAt {u:List V}(c:Tmpl u)(x y:V):Hue:=by classical exact tint (c.red x y) (c.blue x y)
omit [DecidableEq V] in
theorem crossBack {r u:List V}(a:Apart r u)(p:Fixed r u){x y:V}(mx:x∈u)(my:y∈r):
    colourAt (fullTemplate a p) x y=p.2.g x y:=by
  have R:=readCross a p.1.lr p.2.t.lr p.2.g (·≠Hue.blue) mx my
  have B:=readCross a p.1.lb p.2.t.lb p.2.g (·≠Hue.red) mx my
  unfold colourAt;simp only [fullTemplate];rw [propext R,propext B];cases p.2.g x y <;> simp [tint]
#print axioms crossBack
end A5.Components
