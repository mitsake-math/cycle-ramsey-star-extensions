import A5FullTemplate
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem colRed {u:List V}(t:Tmpl u){x y:V}(mx:x∈u)(my:y∈u)(ne:x≠y):
    colourAt t x y≠.blue ↔ t.red x y:=by
  classical
  have h:=t.covers x y mx my ne
  by_cases r:t.red x y <;> by_cases b:t.blue x y <;> simp_all [colourAt,tint]
omit [DecidableEq V] in
theorem colBlue {u:List V}(t:Tmpl u){x y:V}(mx:x∈u)(my:y∈u)(ne:x≠y):
    colourAt t x y≠.red ↔ t.blue x y:=by
  classical
  have h:=t.covers x y mx my ne
  by_cases r:t.red x y <;> by_cases b:t.blue x y <;> simp_all [colourAt,tint]
def crossCondition (r u:List V)(t:Tmpl (r++u)):Prop:=
  ∀x y i j,x∈u→y∈u→i∈r→j∈r→t.red x i→t.red y j→Walk (OnSet t.red u) x y→i=j
noncomputable def scan (r u:List V)(t:Tmpl (r++u))(x i:V):Hue:=if x∈u ∧ i∈r then colourAt t x i else .blue
def leftIncl (r u:List V):r⊆r++u:=fun {_} h=>List.mem_append_left _ h
def rightIncl (r u:List V):u⊆r++u:=fun {_} h=>List.mem_append_right _ h
theorem scanActive {r u:List V}(a:Apart r u)(t:Tmpl (r++u))(x i:V)(p:scan r u t x i≠.blue):x∈u ∧ i∈r ∧ t.red x i:=by
  by_cases m:x∈u ∧ i∈r
  · exact ⟨m.1,m.2,(colRed t (rightIncl r u m.1) (leftIncl r u m.2) (fun e=>a i m.2 (e ▸ m.1))).mp (by simpa [scan,m] using p)⟩
  · exact False.elim (p (by simp [scan,m]))
noncomputable def splitFull {r u:List V}(a:Apart r u)(t:Tmpl (r++u))(ok:crossCondition r u t):Fixed r u:=
  ⟨t.restrict r (leftIncl ..),⟨t.restrict u (rightIncl ..),scan r u t,
    fun x i p=>⟨(scanActive a t x i p).1,(scanActive a t x i p).2.1⟩,
    fun x y i j hi hj w=>by
      have e:=scanActive a t x i hi;have f:=scanActive a t y j hj
      exact ok x y i j e.1 f.1 e.2.1 f.2.1 e.2.2 f.2.2 w⟩⟩
omit [DecidableEq V] in
theorem insideAgreement {u:List V}(p q:Tmpl u)(red:∀x y,x∈u→y∈u→(p.red x y ↔ q.red x y))
    (blue:∀x y,x∈u→y∈u→(p.blue x y ↔ q.blue x y)):p=q:=by
  apply Tmpl.ext <;> funext x y <;> apply propext
  · exact ⟨fun h=>(red x y (p.lr _ _ h).1 (p.lr _ _ h).2).mp h,fun h=>(red x y (q.lr _ _ h).1 (q.lr _ _ h).2).mpr h⟩
  · exact ⟨fun h=>(blue x y (p.lb _ _ h).1 (p.lb _ _ h).2).mp h,fun h=>(blue x y (q.lb _ _ h).1 (q.lb _ _ h).2).mpr h⟩
omit [DecidableEq V] in
theorem getCore {r u:List V}(a:Apart r u)(p:Fixed r u):(fullTemplate a p).restrict r (leftIncl ..)=p.1:=by
  apply insideAgreement
  · intro x y mx my;change (x∈r ∧ y∈r ∧ _) ↔ _;simp only [mx,my,true_and];exact readCore (c:=p.1.red) a p.2.t.lr p.2.g (·≠Hue.blue) mx my
  · intro x y mx my;change (x∈r ∧ y∈r ∧ _) ↔ _;simp only [mx,my,true_and];exact readCore (c:=p.1.blue) a p.2.t.lb p.2.g (·≠Hue.red) mx my
omit [DecidableEq V] in
theorem getSide {r u:List V}(a:Apart r u)(p:Fixed r u):(fullTemplate a p).restrict u (rightIncl ..)=p.2.t:=by
  apply insideAgreement
  · intro x y mx my;change (x∈u ∧ y∈u ∧ _) ↔ _;simp only [mx,my,true_and];exact readSide (e:=p.2.t.red) a p.1.lr p.2.g (·≠Hue.blue) mx my
  · intro x y mx my;change (x∈u ∧ y∈u ∧ _) ↔ _;simp only [mx,my,true_and];exact readSide (e:=p.2.t.blue) a p.1.lb p.2.g (·≠Hue.red) mx my
theorem getCross {r u:List V}(a:Apart r u)(p:Fixed r u):scan r u (fullTemplate a p)=p.2.g:=by
  funext x i;by_cases k:x∈u ∧ i∈r
  · simp [scan,k,crossBack a p k.1 k.2]
  · have z:p.2.g x i=.blue:=Classical.byContradiction (fun h=>k (p.2.support _ _ h));simp [scan,k,z]
omit [DecidableEq V] in
theorem fullCompatible {r u:List V}(a:Apart r u)(p:Fixed r u):crossCondition r u (fullTemplate a p):=by
  intro x y i j x0 y0 i0 j0 xi yj path
  apply p.2.compatible x y i j ((readCross a p.1.lr p.2.t.lr p.2.g (·≠Hue.blue) x0 i0).mp xi) ((readCross a p.1.lr p.2.t.lr p.2.g (·≠Hue.blue) y0 j0).mp yj)
  have q:=congrArg Tmpl.red (getSide a p);change OnSet (fullTemplate a p).red u=p.2.t.red at q;rw [←q];exact path
theorem splitAfterFull {r u:List V}(a:Apart r u)(p:Fixed r u):splitFull a (fullTemplate a p) (fullCompatible a p)=p:=
  Prod.ext (getCore a p) (Decor.ext (getSide a p) (getCross a p))
theorem fullInject {r u:List V}(a:Apart r u)(p q:Fixed r u)(eq:fullTemplate a p=fullTemplate a q):p=q:=by
  apply Prod.ext
  · exact (getCore a p).symm.trans ((congrArg (fun t=>Tmpl.restrict t r (leftIncl r u)) eq).trans (getCore a q))
  · apply Decor.ext
    · exact (getSide a p).symm.trans ((congrArg (fun t=>Tmpl.restrict t u (rightIncl r u)) eq).trans (getSide a q))
    · exact (getCross a p).symm.trans ((congrArg (scan r u) eq).trans (getCross a q))
#print axioms splitAfterFull
#print axioms fullInject
end A5.Components
