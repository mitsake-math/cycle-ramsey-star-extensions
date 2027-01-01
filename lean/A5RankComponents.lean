import A5DegreeLayers
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem imageLe(f g:V→V)(u:List V)(refine:∀x,x∈u→∀y,y∈u→g x=g y→f x=f y):
    (Fib.labels f u).length≤(Fib.labels g u).length:=by
  have nd:((reps f u).map g).Nodup:=by
    apply List.pairwise_map.mpr
    exact (repND f u).imp_of_mem (fun mx my ne eq=>ne (repSep f u _ mx _ my (refine _ (repSub f u mx) _ (repSub f u my) eq)))
  have sub:(reps f u).map g⊆Fib.labels g u:=by
    intro x m;obtain ⟨v,h,rfl⟩:=List.mem_map.mp m;exact (Fib.labelsMem ..).mpr ⟨v,repSub f u h,rfl⟩
  have len:=size_le nd sub;have rf:=congrArg List.length (repMap f u);simp only [List.length_map] at len rf;omega
theorem imageEq(f g:V→V)(u:List V)(rel:∀x,x∈u→∀y,y∈u→(g x=g y ↔ f x=f y)):
   (Fib.labels f u).length=(Fib.labels g u).length:=
  Nat.le_antisymm (imageLe f g u (fun x mx y my=>(rel x mx y my).mp)) (imageLe g f u (fun x mx y my=>(rel x mx y my).mpr))
theorem classesJoin{u X:List V}(inc:X⊆u)(L:Tmpl X)(R:Tmpl (TCount.rest u X)){a:V}(anchor:a∈X)
    (conn:∀x,x∈X→Walk L.red a x):classes (join inc L R).red u=1+classes R.red (TCount.rest u X):=by
  classical
  let Y:=TCount.rest u X;let T:=join inc L R;let f:=classMap T.red T.sr;let g:=classMap R.red R.sr
  have yc(x:V)(y:V)(mx:x∈Y)(ed:T.red x y):y∈Y:=ed.elim (fun e=>False.elim ((restIff.mp mx).2 (L.lr _ _ e).1)) (fun e=>(R.lr _ _ e).2)
  have xc(x:V)(y:V)(mx:x∈X)(ed:T.red x y):y∈X:=ed.elim (fun e=>(L.lr _ _ e).2) (fun e=>False.elim ((restIff.mp (R.lr _ _ e).1).2 mx))
  have feq(x:V)(mx:x∈X):f a=f x:=(classCorrect T.sr).2 _ _ |>.mpr (walkMap (fun _ _ e=>Or.inl e) (conn x mx))
  have same(x:V)(mx:x∈Y)(y:V)(_my:y∈Y):g x=g y ↔ f x=f y:=by
    constructor
    · exact fun e=>(classCorrect T.sr).2 _ _ |>.mpr (walkMap (fun _ _ h=>Or.inr h) ((classCorrect R.sr).2 _ _ |>.mp e))
    · intro e;have c:=walkCut mx yc ((classCorrect T.sr).2 _ _ |>.mp e)
      apply ((classCorrect R.sr).2 _ _).mpr
      apply walkMap (G:=OnSet T.red Y) _ c.2
      intro z t edge;exact edge.2.2.resolve_left (fun hit=>(restIff.mp edge.1).2 (L.lr _ _ hit).1)
  have dis:f a∉Fib.labels f Y:=by
    intro m;obtain ⟨x,mx,e⟩:=(Fib.labelsMem ..).mp m
    exact (restIff.mp mx).2 (walkCut anchor xc ((classCorrect T.sr).2 _ _ |>.mp e.symm)).1
  have eq(x:V):x∈Fib.labels f u ↔ x∈f a::Fib.labels f Y:=by
    constructor
    · intro m;obtain ⟨y,my,e⟩:=(Fib.labelsMem ..).mp m
      by_cases xw:y∈X
      · exact List.mem_cons.mpr (.inl ((feq y xw).trans e).symm)
      · exact List.mem_cons.mpr (.inr ((Fib.labelsMem ..).mpr ⟨y,restIff.mpr ⟨my,xw⟩,e⟩))
    · intro m;rcases List.mem_cons.mp m with e|inside
      · exact (Fib.labelsMem ..).mpr ⟨a,inc anchor,e.symm⟩
      · obtain ⟨y,my,v⟩:=(Fib.labelsMem ..).mp inside
        exact (Fib.labelsMem ..).mpr ⟨y,(restIff.mp my).1,v⟩
  have z:(Fib.labels f u).length=(f a::Fib.labels f Y).length:=
    Nat.le_antisymm (size_le (Fib.labelsNodup ..) (fun x mx=>(eq x).mp mx)) (size_le (List.nodup_cons.mpr ⟨dis,Fib.labelsNodup ..⟩) (fun x mx=>(eq x).mpr mx))
  have right:=imageEq f g Y same
  have z1:classes T.red u=(Fib.labels f u).length:=by simp [classes,T.sr,f]
  have z2:classes R.red Y=(Fib.labels g Y).length:=by simp [classes,R.sr,g]
  change classes T.red u=1+classes R.red Y
  rw [z1,z2,z,List.length_cons,right,Nat.add_comm]
theorem rankJoin{u X:List V}(inc:X⊆u)(L:Tmpl X)(R:Tmpl (TCount.rest u X)){a:V}(anchor:a∈X)
    (conn:∀x,x∈X→Walk L.red a x)(sz:u.length=X.length+(TCount.rest u X).length):
    graphRank (join inc L R).red u=(X.length-1)+graphRank R.red (TCount.rest u X):=by
  have yp:=classesLe R.sr (TCount.rest u X);have xp:=List.length_pos_of_mem anchor
  unfold graphRank;rw [classesJoin inc L R anchor conn];omega
#print axioms classesJoin
#print axioms rankJoin
end A5.Components
