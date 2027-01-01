import A5AllRegularCounts
namespace A5.Components
open ColourWords TCount
variable {V:Type}
def IsPlain {u:List V}(t:Tmpl u):Prop:=∀x y,¬t.wild x y
theorem wildSymm {u:List V}(t:Tmpl u){x y:V}(h:t.wild x y):t.wild y x:=⟨t.sr.2 _ _ h.1,t.sb.2 _ _ h.2⟩
theorem plainCount {u:List V}(t:Tmpl u):IsPlain t ↔ edgeCount t.wild u=0:=by
  classical
  constructor
  · intro p;exact emptyEdgeCount (fun x _ y _=>p x y)
  · intro z x y e
    have ne:x≠y:=fun eq=>t.sr.1 _ (eq ▸ e.1)
    obtain ⟨a,ins,hit⟩:=keyCovers (t.lr _ _ e.1).1 (t.lr _ _ e.1).2 ne
    have wild:t.wild a.1 a.2:=by rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact e;exact wildSymm t e
    have m:a∈(edges u).filter (fun a=>flagEdge t.wild a.1 a.2):=List.mem_filter.mpr ⟨ins,by simp [flagEdge,wild]⟩
    have h:=List.length_pos_of_mem m;rw [countEdgeKeys,z] at h;omega
theorem plainWt {u:List V}(t:Tmpl u):Components.wt 0 t=(by classical exact if IsPlain t then 1 else 0):=by
  classical
  by_cases p:IsPlain t
  · simp [Components.wt,p,(plainCount t).mp p]
  · have z:edgeCount t.wild u≠0:=fun e=>p ((plainCount t).mpr e)
    cases h:edgeCount t.wild u with|zero=>exact False.elim (z h)|succ j=>simp [Components.wt,h,p]
theorem pureBlue {u:List V}{t:Tmpl u}(p:IsPlain t)(x y:V):
    t.blue x y ↔ x∈u ∧ y∈u ∧ x≠y ∧ ¬t.red x y:=by
  constructor
  · intro e;exact ⟨(t.lb _ _ e).1,(t.lb _ _ e).2,fun h=>t.sb.1 _ (h ▸ e),fun r=>p _ _ ⟨r,e⟩⟩
  · rintro ⟨mx,my,ne,no⟩;exact (t.covers x y mx my ne).resolve_left no
theorem pureRedInj {u:List V}{t s:Tmpl u}(p:IsPlain t)(q:IsPlain s)(red:t.red=s.red):t=s:=by
  apply Tmpl.ext red;funext x y;apply propext;rw [pureBlue p,pureBlue q,red]
def liftPlain {u:List V}{G:Graph V}(sg:Simple G)(su:Supported G u):Tmpl u where
  red:=G
  blue:=fun x y=>x∈u ∧ y∈u ∧ x≠y ∧ ¬G x y
  sr:=sg
  sb:=⟨fun _ e=>e.2.2.1 rfl,fun x y e=>⟨e.2.1,e.1,Ne.symm e.2.2.1,fun g=>e.2.2.2 (sg.2 _ _ g)⟩⟩
  lr:=su
  lb:=fun _ _ e=>⟨e.1,e.2.1⟩
  covers:=fun x y mx my ne=>by by_cases g:G x y;exact .inl g;exact .inr ⟨mx,my,ne,g⟩
theorem liftIsPlain {u:List V}{G:Graph V}(sg:Simple G)(su:Supported G u):IsPlain (liftPlain sg su):=fun _ _ w=>w.2.2.2.2 w.1
noncomputable def pureList {u:List V}(L:List (Tmpl u)):List (Tmpl u):=by classical exact L.filter fun t=>decide (IsPlain t)
theorem pureListIff{u:List V}{L:List (Tmpl u)}{t:Tmpl u}:t∈pureList L ↔ t∈L ∧ IsPlain t:=by classical simp [pureList]
theorem pureCard {u:List V}(L:List (Tmpl u)):(pureList L).length=(L.map (Components.wt 0)).sum:=by
  classical
  induction L with
  | nil=>rfl
  | cons t l ih=>by_cases p:IsPlain t <;> simp [pureList,plainWt,p,Nat.add_comm] at ih ⊢ <;> omega
noncomputable def toPlainGraphs {u:List V}(L:List (Tmpl u)):List (Graph V):=(pureList L).map Tmpl.red
theorem graphListND{u:List V}{L:List (Tmpl u)}(nd:L.Nodup):(toPlainGraphs L).Nodup:=by
  classical
  have h:(pureList L).Nodup:=nd.filter _
  apply List.pairwise_map.mpr
  exact h.imp_of_mem (fun a b ne eq=>ne (pureRedInj (pureListIff.mp a).2 (pureListIff.mp b).2 eq))
theorem graphListLength {u:List V}(L:List (Tmpl u)):(toPlainGraphs L).length=(L.map (Components.wt 0)).sum:=by
  rw [toPlainGraphs,List.length_map,pureCard]
#print axioms plainCount
#print axioms pureRedInj
#print axioms graphListND
#print axioms graphListLength
end A5.Components
