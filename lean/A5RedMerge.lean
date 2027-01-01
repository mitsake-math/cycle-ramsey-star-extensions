import A5RedComponents
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
theorem restIff {u X:List V}{x:V}:x∈rest u X ↔ x∈u ∧ x∉X:=by simp [rest]
omit [DecidableEq V] in
theorem Tmpl.ext {u:List V}{p q:Tmpl u}(r:p.red=q.red)(b:p.blue=q.blue):p=q:=by cases p;cases q;cases r;cases b;rfl
omit [DecidableEq V] in
theorem crossingSwap {X Y:List V}{x y:V}(e:crossing X Y x y):crossing X Y y x:=by rcases e with h|h;exact .inr ⟨h.2,h.1⟩;exact .inl ⟨h.2,h.1⟩
def join {u X:List V}(inc:X⊆u)(l:Tmpl X)(r:Tmpl (rest u X)):Tmpl u where
  red x y:=l.red x y ∨ r.red x y
  blue x y:=l.blue x y ∨ r.blue x y ∨ crossing X (rest u X) x y
  sr:=⟨fun x h=>h.elim (l.sr.1 x) (r.sr.1 x),fun x y h=>h.elim (fun e=>.inl (l.sr.2 _ _ e)) (fun e=>.inr (r.sr.2 _ _ e))⟩
  sb:=⟨fun x h=>by rcases h with h|h|h|h;exact l.sb.1 _ h;exact r.sb.1 _ h;exact (restIff.mp h.2).2 h.1;exact (restIff.mp h.1).2 h.2,
    fun x y h=>h.elim (fun e=>.inl (l.sb.2 _ _ e)) (fun e=>.inr (e.elim (fun d=>.inl (r.sb.2 _ _ d)) (fun d=>.inr (crossingSwap d))))⟩
  lr x y h:=by rcases h with h|h;have e:=l.lr _ _ h;exact ⟨inc e.1,inc e.2⟩;have e:=r.lr _ _ h;exact ⟨(restIff.mp e.1).1,(restIff.mp e.2).1⟩
  lb x y h:=by
    rcases h with h|h|h|h
    · have e:=l.lb _ _ h;exact ⟨inc e.1,inc e.2⟩
    · have e:=r.lb _ _ h;exact ⟨(restIff.mp e.1).1,(restIff.mp e.2).1⟩
    · exact ⟨inc h.1,(restIff.mp h.2).1⟩
    · exact ⟨(restIff.mp h.1).1,inc h.2⟩
  covers x y mx my ne:=by
    by_cases hx:x∈X <;> by_cases hy:y∈X
    · exact (l.covers _ _ hx hy ne).elim (fun e=>.inl (.inl e)) (fun e=>.inr (.inl e))
    · exact .inr (.inr (.inr (.inl ⟨hx,restIff.mpr ⟨my,hy⟩⟩)))
    · exact .inr (.inr (.inr (.inr ⟨restIff.mpr ⟨mx,hx⟩,hy⟩)))
    · exact (r.covers _ _ (restIff.mpr ⟨mx,hx⟩) (restIff.mpr ⟨my,hy⟩) ne).elim (fun e=>.inl (.inr e)) (fun e=>.inr (.inr (.inl e)))
theorem leftInverse {u X:List V}(inc:X⊆u)(l:Tmpl X)(r:Tmpl (rest u X)):(join inc l r).restrict X inc=l:=by
  apply Tmpl.ext <;> funext x y <;> apply propext
  · constructor
    · rintro ⟨m,_,h|h⟩;exact h;exact False.elim ((restIff.mp (r.lr _ _ h).1).2 m)
    · intro h;have z:=l.lr _ _ h;exact ⟨z.1,z.2,.inl h⟩
  · constructor
    · rintro ⟨m,n,h|h|h|h⟩;exact h;exact False.elim ((restIff.mp (r.lb _ _ h).1).2 m);exact False.elim ((restIff.mp h.2).2 n);exact False.elim ((restIff.mp h.1).2 m)
    · intro h;have z:=l.lb _ _ h;exact ⟨z.1,z.2,.inl h⟩
theorem rightInverse {u X:List V}(inc:X⊆u)(l:Tmpl X)(r:Tmpl (rest u X)):
  (join inc l r).restrict (rest u X) (fun _ m=>(restIff.mp m).1)=r:=by
  apply Tmpl.ext <;> funext x y <;> apply propext
  · constructor
    · rintro ⟨m,_,h|h⟩;exact False.elim ((restIff.mp m).2 (l.lr _ _ h).1);exact h
    · intro h;have z:=r.lr _ _ h;exact ⟨z.1,z.2,.inr h⟩
  · constructor
    · rintro ⟨m,n,h|h|h|h⟩;exact False.elim ((restIff.mp m).2 (l.lb _ _ h).1);exact h;exact False.elim ((restIff.mp m).2 h.1);exact False.elim ((restIff.mp n).2 h.2)
    · intro h;have z:=r.lb _ _ h;exact ⟨z.1,z.2,.inr (.inl h)⟩
theorem splitInverse {u:List V}(t:Tmpl u)(a:V):
  let X:=blockOf t a
  let inc:X⊆u:=fun z m=>((blockMem t a z).mp m).1
  join inc (t.restrict X inc) (t.restrict (rest u X) (fun _ m=>(restIff.mp m).1))=t:=by
  classical
  intro X inc;apply Tmpl.ext <;> funext x y <;> apply propext
  · constructor
    · rintro (h|h);exact h.2.2;exact h.2.2
    · intro e;have both:=t.lr _ _ e;by_cases m:x∈X
      · exact .inl ⟨m,blockClosed t a m e,e⟩
      · have n:y∉X:=fun h=>m (blockClosed t a h (t.sr.2 _ _ e));exact .inr ⟨restIff.mpr ⟨both.1,m⟩,restIff.mpr ⟨both.2,n⟩,e⟩
  · constructor
    · rintro (h|h|h);exact h.2.2;exact h.2.2;exact (onlyBlue t a h).2
    · intro e;have both:=t.lb _ _ e
      by_cases m:x∈X <;> by_cases n:y∈X
      · exact .inl ⟨m,n,e⟩
      · exact .inr (.inr (.inl ⟨m,restIff.mpr ⟨both.2,n⟩⟩))
      · exact .inr (.inr (.inr ⟨restIff.mpr ⟨both.1,m⟩,n⟩))
      · exact .inr (.inl ⟨restIff.mpr ⟨both.1,m⟩,restIff.mpr ⟨both.2,n⟩,e⟩)
#print axioms splitInverse
#print axioms leftInverse
#print axioms rightInverse
end A5.Components
