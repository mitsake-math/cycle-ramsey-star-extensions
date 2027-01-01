import A5BrandtLow
import A5CrossWords
import A5AnchoredParts
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
/-- A local template on a list of labels; edges off the list are absent. -/
structure Tmpl (u:List V) where
  red:Graph V
  blue:Graph V
  sr:Simple red
  sb:Simple blue
  lr:∀x y,red x y→x∈u ∧ y∈u
  lb:∀x y,blue x y→x∈u ∧ y∈u
  covers:∀x y,x∈u→y∈u→x≠y→red x y ∨ blue x y
def Tmpl.wild {u:List V}(t:Tmpl u):Graph V:=fun x y=>t.red x y ∧ t.blue x y
def Tmpl.restrict {u:List V}(t:Tmpl u)(l:List V)(sub:l⊆u):Tmpl l where
  red:=OnSet t.red l
  blue:=OnSet t.blue l
  sr:=simpleOnSet t.sr l
  sb:=simpleOnSet t.sb l
  lr _ _ h:=⟨h.1,h.2.1⟩
  lb _ _ h:=⟨h.1,h.2.1⟩
  covers x y mx my ne:=(t.covers x y (sub mx) (sub my) ne).elim (fun h=>.inl ⟨mx,my,h⟩) (fun h=>.inr ⟨mx,my,h⟩)
noncomputable def blockOf {u:List V}(t:Tmpl u)(a:V):List V:=by classical exact u.filter (fun x=>decide (Walk t.red a x))
omit [DecidableEq V] in
theorem blockMem {u:List V}(t:Tmpl u)(a x:V):x∈blockOf t a ↔ x∈u ∧ Walk t.red a x:=by classical simp [blockOf]
omit [DecidableEq V] in
theorem rootKey {a:V}{l:List V}(T:Tmpl (a::l)):
    blockOf T a∈anchored a l ((blockOf T a).length-1):=by
  classical
  have eq:blockOf T a=a::l.filter (fun x=>decide (Walk T.red a x)):=by simp [blockOf,Walk.refl]
  simp only [eq,List.length_cons,Nat.add_sub_cancel];apply List.mem_map.mpr
  exact ⟨_,subsFilter l _,rfl⟩
omit [DecidableEq V] in
theorem walkMap {G D:Graph V}{a x:V}(f:∀u v,G u v→D u v)(w:Walk G a x):Walk D a x:=by
  induction w with|refl=>exact .refl|step h e ih=>exact .step ih (f _ _ e)
omit [DecidableEq V] in
theorem walkCut {G:Graph V}{X:List V}{a x:V}(ma:a∈X)(closed:∀u v,u∈X→G u v→v∈X)(w:Walk G a x):
    x∈X ∧ Walk (OnSet G X) a x:=by
  induction w with
  | refl=>exact ⟨ma,.refl⟩
  | step h e ih=>have m:=closed _ _ ih.1 e;exact ⟨m,.step ih.2 ⟨ih.1,m,e⟩⟩
omit [DecidableEq V] in
theorem blockClosed {u:List V}(t:Tmpl u)(a:V){x y:V}(mx:x∈blockOf t a)(e:t.red x y):y∈blockOf t a:=
  (blockMem t _ _).mpr ⟨(t.lr _ _ e).2,.step ((blockMem t _ _).mp mx).2 e⟩
omit [DecidableEq V] in
theorem blockRootConnected {u:List V}(t:Tmpl u){a:V}(ma:a∈u){x:V}(mx:x∈blockOf t a):
  Walk (OnSet t.red (blockOf t a)) a x:=
  (walkCut ((blockMem t _ _).mpr ⟨ma,.refl⟩) (fun _ _ m h=>blockClosed t a m h) ((blockMem t _ _).mp mx).2).2
def crossing (X Y:List V):Graph V:=fun a b=>(a∈X ∧ b∈Y) ∨ (a∈Y ∧ b∈X)
theorem onlyBlue {u:List V}(t:Tmpl u)(a:V){x y:V}(cr:crossing (blockOf t a) (rest u (blockOf t a)) x y):¬t.red x y ∧ t.blue x y:=by
  have left {i j:V}(mi:i∈blockOf t a)(mj:j∈rest u (blockOf t a)):¬t.red i j ∧ t.blue i j:=by
    have z:=List.mem_filter.mp mj;have no:j∉blockOf t a:=of_decide_eq_true z.2
    have nr:¬t.red i j:=fun h=>no (blockClosed t a mi h)
    have ij:i≠j:=fun e=>no (e ▸ mi)
    exact ⟨nr,(t.covers i j ((blockMem t _ _).mp mi).1 z.1 ij).resolve_left nr⟩
  rcases cr with ⟨u,v⟩|⟨v,u⟩
  · exact left u v
  · have h:=left u v;exact ⟨fun e=>h.1 (t.sr.2 _ _ e),t.sb.2 _ _ h.2⟩
omit [DecidableEq V] in
theorem blockCharacterized {u:List V}(t:Tmpl u){a:V}(_ma:a∈u)(X:List V)(mx:a∈X)(sub:X⊆u)
    (reaches:∀x,x∈X→Walk (OnSet t.red X) a x)(closed:∀x y,x∈X→t.red x y→y∈X):
    ∀x,x∈X ↔ x∈blockOf t a:=by
  intro x;constructor
  · intro m;exact (blockMem t _ _).mpr ⟨sub m,walkMap (fun _ _ e=>e.2.2) (reaches x m)⟩
  · intro m;exact (walkCut mx closed ((blockMem t _ _).mp m).2).1
#print axioms rootKey
#print axioms blockRootConnected
#print axioms onlyBlue
#print axioms blockCharacterized
end A5.Components
