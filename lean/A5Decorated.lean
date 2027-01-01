import A5CrossWeight
namespace A5.Components
open TCount ColourWords CrossRows
variable {V:Type} [DecidableEq V]
/-- Actual internal ternary edge relations and the actual colours of every outside-to-core crossing pair. -/
structure Decor (roots u:List V) where
  t:Tmpl u
  g:V→V→Hue
  support:supported roots u g
  compatible:∀x y i j,g x i≠.blue→g y j≠.blue→Walk t.red x y→i=j
omit [DecidableEq V] in
theorem Decor.ext {r u:List V}{A B:Decor r u}(t:A.t=B.t)(g:A.g=B.g):A=B:=by
  cases A;cases B;cases t;cases g;rfl
def limited (g:V→V→Hue)(X:List V)(x i:V):Hue:=if x∈X then g x i else .blue
def Decor.restr {roots u:List V}(d:Decor roots u)(X:List V)(inc:X⊆u):Decor roots X where
  t:=d.t.restrict X inc
  g:=limited d.g X
  support x i hi:=by
    by_cases m:x∈X
    · have c:d.g x i≠.blue:=by simpa [limited,m] using hi
      exact ⟨m,(d.support _ _ c).2⟩
    · exact False.elim (hi (by simp [limited,m]))
  compatible x y i j hi hj path:=by
    have h(x r:V)(p:limited d.g X x r≠.blue):d.g x r≠.blue:=by by_cases m:x∈X <;> simp_all [limited]
    exact d.compatible x y i j (h _ _ hi) (h _ _ hj) (walkMap (fun _ _ e=>e.2.2) path)
def paste (X:List V)(g h:V→V→Hue)(x r:V):Hue:=if x∈X then g x r else h x r
def glue {roots u X:List V}(inc:X⊆u)(L:Tmpl X)(m:CrossRows.Mark V)(ok:m∈choices roots X.length)
    (d:Decor roots (rest u X)):Decor roots u where
  t:=join inc L d.t
  g:=paste X (paint X m) d.g
  support x i hx:=by
    by_cases mx:x∈X
    · have r:=paintSupported ok x i (by simpa [paste,mx] using hx);exact ⟨inc mx,r.2⟩
    · have r:=d.support x i (by simpa [paste,mx] using hx);exact ⟨(restIff.mp r.1).1,r.2⟩
  compatible x y i j hi hj path:=by
    by_cases mx:x∈X
    · have closed(v z:V)(mv:v∈X)(e:(join inc L d.t).red v z):z∈X:=by
        rcases e with e|e;exact (L.lr _ _ e).2;exact False.elim ((restIff.mp (d.t.lr _ _ e).1).2 mv)
      have my:=(walkCut mx closed path).1;exact paintExclusive X m x y i j (by simpa [paste,mx] using hi) (by simpa [paste,my] using hj)
    · have xi:d.g x i≠.blue:=by simpa [paste,mx] using hi
      have xx: x∈rest u X:=(d.support x i xi).1
      have closed(v z:V)(mv:v∈rest u X)(e:(join inc L d.t).red v z):z∈rest u X:=by
        rcases e with e|e;exact False.elim ((restIff.mp mv).2 (L.lr _ _ e).1);exact (d.t.lr _ _ e).2
      obtain ⟨yy,cut⟩:=walkCut xx closed path
      have ny: y∉X:=(restIff.mp yy).2
      apply d.compatible x y i j xi (by simpa [paste,ny] using hj)
      apply walkMap _ cut;intro v z e;rcases e.2.2 with bad|good;exact False.elim ((restIff.mp e.1).2 (L.lr _ _ bad).1);exact good
noncomputable def decoWt {roots u:List V}(w:Nat)(d:Decor roots u):Nat:=wt w d.t*multiplier roots u d.g w
theorem glueWt {roots u X:List V}(nr:roots.Nodup)(nx:X.Nodup)(inc:X⊆u)(canon:u.filter (fun x=>decide (x∈X))=X)
    (L:Tmpl X)(m:CrossRows.Mark V)(ok:m∈choices roots X.length)(d:Decor roots (rest u X))(w:Nat):
    decoWt w (glue inc L m ok d)=wt w L *crossWeight w m *decoWt w d:=by
  have p:(X++rest u X).Perm u:=by
    have z:=List.filter_append_perm (fun x=>decide (x∈X)) u;rw [canon] at z;simpa [rest] using z
  have cut:=countSplit (roots:=roots) p (paste X (paint X m) d.g) (paint X m) d.g
    (fun x mx r=>by simp [paste,mx]) (fun x mx r=>by simp [paste,(restIff.mp mx).2])
  have mu:multiplier roots u (paste X (paint X m) d.g) w=crossWeight w m*multiplier roots (rest u X) d.g w:=by
    unfold multiplier;rw [cut,Nat.pow_add];rw [←paintMultiplier nr nx ok w];rfl
  change wt w (join inc L d.t)*multiplier roots u (paste X (paint X m) d.g) w=_
  rw [joinWeight inc canon,mu];simp [decoWt,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
#print axioms glue
#print axioms glueWt
end A5.Components
