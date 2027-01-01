import A5RimOre
namespace A5
variable {V : Type} [DecidableEq V]

theorem independentFilter {G : Graph V} {n : Nat} (c : Cycle G n) (p : V→Bool)
    (indep : ∀a,a∈c.s → p a=true → ¬p (c.next a)=true) :
    2*(c.s.filter p).length≤n := by
  let A:=c.s.filter p
  have na : A.Nodup := c.nd.filter _
  have inA {a : V} (m:a∈A) : a∈c.s := (List.mem_filter.mp m).1
  have ns : (A.map c.next).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun mx my ne eq => ne ((c.inv _ (inA mx)).symm.trans ((congrArg c.prev eq).trans (c.inv _ (inA my))))) na)
  have joined : (A++A.map c.next).Nodup := List.pairwise_append.mpr ⟨na,ns,by
    intro a ma b mb eq;obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mb
    exact indep _ (inA mx) (List.mem_filter.mp mx).2 (eq▸(List.mem_filter.mp ma).2)⟩
  have sub : A++A.map c.next⊆c.s := by
    intro i m;rcases List.mem_append.mp m with h|h;exact inA h
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp h;exact c.inside _ (inA mx)
  have w:=size_le joined sub;simp only [List.length_append,List.length_map,c.len] at w
  change 2*A.length≤n;omega

theorem oddRimJoin {R : Graph V} (sr : Simple R) {W Y : List V} (nw : W.Nodup) (ny : Y.Nodup)
    (dis : ∀j,j∈Y → j∉W) (cr : ∀i j,i∈W → j∈Y → R i j) (cl : ∀x,x∈W → ∀y,y∈W → x≠y → R x y)
    {k : Nat} (hk : 2≤k) (lw : W.length=k+1) (ly : Y.length=k) : Nonempty (Cycle R (2*k+1)) := by
  match W,nw,lw,dis,cr,cl with
  | [],_,h,_,_,_ => simp at h
  | [_],_,h,_,_,_ => simp at h;omega
  | a::b::l,nw,lw,dis,cr,cl =>
    have len : l.length+1=k := by simp only [List.length_cons] at lw;omega
    obtain ⟨w,ch,nd,sz,_⟩:=intersperseCross sr l Y nw ny dis cr (by omega) (.inr (by omega))
    have p : (w++[b]).Perm (b::w) := by simp
    have ab : a≠b := fun eq => (List.nodup_cons.mp nw).1 (by simp [eq])
    exact closeChain (a:=a) (l:=w++[b]) ((p.cons a).symm.nodup nd) (by simp;omega) (by omega)
      (chainAdd ch (show Chain R b [] a from cl b (by simp) a (by simp) (Ne.symm ab)))

/-- The hard 3k+1 local step in the graph/complement circumference bound:
if the saturated blue graph's longest cycle has order 2k then red contains
a (2k+1)-cycle. No Ramsey or Brandt hypothesis occurs. -/
theorem criticalCircumferenceStep {H : Host V} {R B : Graph V} {k : Nat} (c : Cycle B (2*k))
    (sr : Simple R) (sb : Simple B) (cover : ∀a b,a≠b → R a b ∨ B a b)
    (hk : 3≤k) (sz : H.all.length=3*k+1) (maxi : MaxCycleAt B (2*k))
    (high : ∀x y,B x y → H.all.length≤degOn B x H.all+degOn B y H.all+1) :
    Nonempty (Cycle R (2*k+1)) := by
  classical
  obtain ⟨f⟩:=makeRimOutside H c sz
  rcases exteriorDichotomy c sb hk sz maxi high f with empty|clique
  · let mark (a : V) := decide (∃x,x∈f.X ∧ B x a)
    have indep : ∀a,a∈c.s → mark a=true → ¬mark (c.next a)=true := by
      intro a ma h g
      obtain ⟨x,mx,xa⟩:=of_decide_eq_true h
      obtain ⟨y,my,yb⟩:=of_decide_eq_true g
      exact noConsecutiveActive c sb hk sz maxi high f empty ma mx my xa yb
    let quiet:=c.s.filter (fun a => !(mark a))
    have cnt:=independentFilter c mark indep
    have cut:=cutLength c.s mark
    have cap : k≤quiet.length := by change k≤(c.s.filter _).length;rw [c.len] at cut;omega
    let Y:=quiet.take k
    have ny : Y.Nodup := (c.nd.filter _).sublist (List.take_sublist ..)
    have ly : Y.length=k := by simp [Y,Nat.min_eq_left cap]
    have mq {a : V} (m : a∈Y) : a∈quiet := List.mem_of_mem_take m
    have off {a : V} (m : a∈Y) : a∉f.X := fun w => (f.outside _).mp w (List.mem_filter.mp (mq m)).1
    apply oddRimJoin sr f.nd ny (fun _ m => off m) ?_ ?_ (by omega) f.len ly
    · intro x a mx ma
      apply (cover x a (fun eq => off ma (eq▸mx))).resolve_right;intro xa
      have h : mark a=true := by apply decide_eq_true;exact ⟨x,mx,xa⟩
      have v := (List.mem_filter.mp (mq ma)).2
      change (!(mark a))=true at v;simp [h] at v
    · intro x mx y my ne;exact (cover _ _ ne).resolve_right (empty _ mx _ my)
  · exact (eliminateExteriorClique c sb hk sz maxi high f clique).elim
#print axioms criticalCircumferenceStep
end A5

