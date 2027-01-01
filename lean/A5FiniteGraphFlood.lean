import A5BridgeFastAlgorithm
namespace A5.FiniteCheck
open Components
variable {V:Type} [DecidableEq V]
abbrev BGraph (V:Type):=V→V→Bool
def rel(g:BGraph V):Graph V:=fun x y=>g x y=true
def stepPred(g:BGraph V)(U:List V)(x:V):Bool:=decide (x∉U) && U.any (fun y=>g y x)
def next(H:Host V)(g:BGraph V)(U:List V):Option V:=H.all.find? (stepPred g U)
def grow(H:Host V)(g:BGraph V):(fuel:Nat)→List V→List V
  | 0,U=>U
  | n+1,U=>match next H g U with|none=>U|some x=>grow H g n (x::U)
theorem growsCorrect(H:Host V)(g:BGraph V)(a:V)(fuel:Nat)(U:List V)(du:U.Nodup)(ax:a∈U)
    (all:∀x,x∈U→Walk (rel g) a x)(left:H.all.length≤U.length+fuel):
    ∀x,x∈grow H g fuel U ↔ Walk (rel g) a x:=by
  induction fuel generalizing U with
  | zero=>
    intro x;constructor
    · exact all x
    · intro _;change x∈U;apply Classical.byContradiction;intro xm
      have dn:(x::U).Nodup:=List.nodup_cons.mpr ⟨xm,du⟩
      have z:=size_le dn (w:=H.all) (fun i _=>H.full i);simp at z left;omega
  | succ n ih=>
    rw [grow];split
    next e=>
      have off:=List.find?_eq_none.mp e
      have closed(i j:V)(m:i∈U)(eg:rel g i j):j∈U:=by
        apply Classical.byContradiction;intro jn
        have pred:stepPred g U j=true:=by simp [stepPred,jn];exact ⟨i,m,eg⟩
        exact (off j (H.full j)) pred
      intro x;exact ⟨all x,fun w=>(walkCut ax closed w).1⟩
    next x e=>
      have yes:=List.find?_some e
      have p:x∉U ∧ ∃z,z∈U ∧ g z x=true:=by simpa [stepPred] using yes
      obtain ⟨z,zm,ed⟩:=p.2
      exact ih (x::U) (List.nodup_cons.mpr ⟨p.1,du⟩) (List.mem_cons_of_mem x ax)
        (fun y ym=>(List.mem_cons.mp ym).elim (fun eq=>eq ▸ (all z zm).step ed) (all y)) (by simp;omega)
def component(H:Host V)(g:BGraph V)(a:V):List V:=grow H g H.all.length [a]
theorem componentIff(H:Host V)(g:BGraph V)(a x:V):x∈component H g a ↔ Walk (rel g) a x:=
  growsCorrect H g a _ [a] (by simp) (by simp) (by intro y h;simp at h;cases h;exact .refl) (by simp) x
def rootLabel(H:Host V)(g:BGraph V)(x:V):V:=((H.all.find? fun y=>decide (y∈component H g x))).getD x
theorem labelsTrue(H:Host V)(g:BGraph V)(sg:Simple (rel g))(x y:V):
    rootLabel H g x=rootLabel H g y ↔ Walk (rel g) x y:=by
  have here(a:V):rootLabel H g a∈component H g a:=by
    have ma: a∈component H g a:=(componentIff ..).mpr .refl
    unfold rootLabel;cases e:H.all.find? (fun y=>decide (y∈component H g a)) with
    | none=>exact ma
    | some z=>have hh:=List.find?_some e;exact of_decide_eq_true hh
  constructor
  · intro h;have px:=(componentIff ..).mp (here x);have py:=(componentIff ..).mp (here y)
    rw [←h] at py;exact px.concat (py.flip sg)
  · intro w
    have eq:(fun z=>decide (z∈component H g x))=(fun z=>decide (z∈component H g y)):=by
      funext z;apply decide_eq_decide.mpr;rw [componentIff,componentIff]
      exact ⟨fun q=>(w.flip sg).concat q,fun q=>w.concat q⟩
    unfold rootLabel;rw [eq]
    cases h:H.all.find? (fun z=>decide (z∈component H g y)) with
    | some z=>rfl
    | none=>exact False.elim (List.find?_eq_none.mp h y (H.full y) (decide_eq_true ((componentIff ..).mpr Walk.refl)))
#print axioms componentIff
#print axioms labelsTrue
end A5.FiniteCheck
