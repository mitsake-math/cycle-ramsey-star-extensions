import A5RecoverTemplate
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem gluingGraph {r u:List V}{G:Graph V}(sg:Simple G)(loc:∀x y,G x y→x∈r++u ∧ y∈r++u)(g:V→V→Hue)(test:Hue→Prop)
    (correct:∀x i,x∈u→i∈r→(test (g x i) ↔ G x i)):combined r u (OnSet G r) (OnSet G u) g test=G:=by
  funext x y;apply propext;constructor
  · rintro (c|e|z|z);exact c.2.2;exact e.2.2;exact (correct _ _ z.1 z.2.1).mp z.2.2;exact sg.2 _ _ ((correct _ _ z.1 z.2.1).mp z.2.2)
  · intro h;have s:=loc x y h
    rcases List.mem_append.mp s.1 with xr|xu <;> rcases List.mem_append.mp s.2 with yr|yu
    · exact .inl ⟨xr,yr,h⟩
    · exact .inr (.inr (.inr ⟨yu,xr,(correct _ _ yu xr).mpr (sg.2 _ _ h)⟩))
    · exact .inr (.inr (.inl ⟨xu,yr,(correct _ _ xu yr).mpr h⟩))
    · exact .inr (.inl ⟨xu,yu,h⟩)
theorem fullAfterSplit {r u:List V}(a:Apart r u)(t:Tmpl (r++u))(ok:crossCondition r u t):fullTemplate a (splitFull a t ok)=t:=by
  apply Tmpl.ext
  · apply gluingGraph t.sr t.lr (scan r u t) (·≠Hue.blue);intro x i hx hi
    have n:x≠i:=fun e=>a i hi (e ▸ hx);simpa [scan,hx,hi] using colRed t (rightIncl r u hx) (leftIncl r u hi) n
  · apply gluingGraph t.sb t.lb (scan r u t) (·≠Hue.red);intro x i hx hi
    have n:x≠i:=fun e=>a i hi (e ▸ hx);simpa [scan,hx,hi] using colBlue t (rightIncl r u hx) (leftIncl r u hi) n
def fullAllowed (r u:List V)(t:Tmpl (r++u)):Prop:=crossCondition r u t ∧
    (edgeCount t.blue r≤1 ∨ ∃z,z∈r ∧ degOn t.blue z (r.erase z)=1 ∧ edgeCount t.blue (r.erase z)=1 ∧ ∀x,x∈u→¬t.blue x z)
omit [DecidableEq V] in
private theorem locDeg {G D:Graph V}{l:List V}{x:V}(h:∀y,y∈l→(G x y ↔ D x y)):degOn G x l=degOn D x l:=by
  classical
  unfold degOn;apply congrArg List.length;apply List.filter_congr;intro y my;change decide (G x y)=decide (D x y);exact decide_eq_decide.mpr (h y my)
theorem fullIff {r u:List V}(a:Apart r u)(p:Fixed r u):fullAllowed r u (fullTemplate a p) ↔ allowed p:=by
  let t:=fullTemplate a p
  have core (x y:V)(mx:x∈r)(my:y∈r):t.blue x y↔p.1.blue x y:=readCore (c:=p.1.blue) a p.2.t.lb p.2.g (·≠Hue.red) mx my
  have num(l:List V)(sub:l⊆r):edgeCount t.blue l=edgeCount p.1.blue l:=edgeLocal (fun x y mx my=>core x y (sub mx) (sub my))
  have nog(z:V)(mz:z∈r):(∀x,x∈u→¬t.blue x z) ↔ absent p.2 z:=by
    constructor
    · intro h x mx;have eq:=readCross a p.1.lb p.2.t.lb p.2.g (·≠Hue.red) mx mz
      exact Classical.byContradiction (fun e=>h x mx (eq.mpr e))
    · intro h x mx e;have eq:=readCross a p.1.lb p.2.t.lb p.2.g (·≠Hue.red) mx mz;exact (eq.mp e) (h x mx)
  have special(z:V)(mz:z∈r): (degOn t.blue z (r.erase z)=1 ∧ edgeCount t.blue (r.erase z)=1 ∧ ∀x,x∈u→¬t.blue x z) ↔ twoBlue p.1 z ∧ absent p.2 z:=by
    have sub:r.erase z⊆r:=List.erase_subset
    rw [locDeg (fun y m=>core z y mz (sub m)),num _ sub,nog z mz];simp only [twoBlue,and_assoc]
  change (crossCondition r u t ∧ (edgeCount t.blue r≤1 ∨ _)) ↔ (edgeCount p.1.blue r≤1 ∨ _)
  rw [num _ (fun _ m=>m)];constructor
  · rintro ⟨_,lo|⟨z,m,h⟩⟩;exact .inl lo;exact .inr ⟨z,m,(special z m).mp h⟩
  · intro h;refine ⟨fullCompatible a p,?_⟩;rcases h with lo|⟨z,m,g⟩;exact .inl lo;exact .inr ⟨z,m,(special z m).mpr g⟩
noncomputable def fixedTemplates {r u:List V}(a:Apart r u)(nr:r.Nodup)(nu:u.Nodup):List (Tmpl (r++u)):=(fixedAll nr nu).map (fullTemplate a)
theorem fixedTemplatesIff {r u:List V}(a:Apart r u)(nr:r.Nodup)(nu:u.Nodup)(t:Tmpl (r++u)):t∈fixedTemplates a nr nu ↔ fullAllowed r u t:=by
  constructor
  · intro m;obtain ⟨p,mp,rfl⟩:=List.mem_map.mp m;exact (fullIff a p).mpr ((fixedIff nr nu p).mp mp)
  · intro h;let p:=splitFull a t h.1;have e:fullTemplate a p=t:=fullAfterSplit a t h.1
    exact List.mem_map.mpr ⟨p,(fixedIff nr nu _).mpr ((fullIff a p).mp (e ▸ h)),e⟩
theorem fixedTemplatesND {r u:List V}(a:Apart r u)(nr:r.Nodup)(nu:u.Nodup)(x:V)(mx:x∈u):(fixedTemplates a nr nu).Nodup:=mapDistinct (fullInject a) (fixedND nr nu x mx)
#print axioms fullAfterSplit
#print axioms fixedTemplatesIff
#print axioms fixedTemplatesND
end A5.Components
