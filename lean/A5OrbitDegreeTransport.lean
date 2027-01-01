import A5OrbitSize
namespace A5.FiniteCheck
open Components Equality
set_option linter.unusedSectionVars false
variable {V:Type}[DecidableEq V]
theorem sameSymm {G D:Graph V}(h:SameGraph G D):SameGraph D G:=by
  obtain ⟨e,p⟩:=h;let b:Bijective e.f:=⟨e.inj,e.onto⟩
  refine ⟨⟨_,(invBij b).1,(invBij b).2⟩,?_⟩
  intro x y;change D x y ↔ G (invF e.f b x) (invF e.f b y)
  rw [p,finv e.f b x,finv e.f b y]
theorem sameTrans {G D C:Graph V}(a:SameGraph G D)(b:SameGraph D C):SameGraph G C:=by
  obtain ⟨e,h⟩:=a;obtain ⟨f,p⟩:=b
  let comp:=compBij (show Bijective f.f from ⟨f.inj,f.onto⟩) (show Bijective e.f from ⟨e.inj,e.onto⟩)
  exact ⟨⟨_,comp.1,comp.2⟩,fun x y=>(h x y).trans (p _ _)⟩
theorem pushOld{F D R B:Graph V}(e:Relabel V V)(p:Preserves e F D)(o:Old F R B):
    Old D (push R e.f) (push B e.f):=by
  let be:Bijective e.f:=⟨e.inj,e.onto⟩;refine ⟨simplePush o.1 be,simplePush o.2.1 be,?_,?_⟩
  · intro i j;obtain ⟨x,rfl⟩:=e.onto i;obtain ⟨y,rfl⟩:=e.onto j;intro ne
    rw [pushRel R e.f be,pushRel B e.f be];exact o.2.2.1 x y (fun z=>ne (congrArg e.f z))
  · intro i j;obtain ⟨x,rfl⟩:=e.onto i;obtain ⟨y,rfl⟩:=e.onto j
    rw [←p,pushRel R e.f be,pushRel B e.f be];exact o.2.2.2 _ _
theorem cyclePull {V W:Type}(e:V→W)(b:∀x y,e x=e y→x=y){R:Graph V}{D:Graph W}
    (h:∀x y,R x y→D (e x) (e y)){n:Nat}(sz:3≤n)(no:¬Nonempty (Cycle D n)):¬Nonempty (Cycle R n):=by
  rintro ⟨c⟩;exact no (mapSimpleCycle e b h sz c)
theorem feasibleTransport{F D:Graph V}(iso:SameGraph F D){n k:Nat}(hn:3≤n)(hs:3≤2*k)(f:Feasible F n k):Feasible D n k:=by
  obtain ⟨e,p⟩:=iso;obtain ⟨R,B,sr,sb,cv,fw,nr,nb⟩:=f;let eb:Bijective e.f:=⟨e.inj,e.onto⟩
  have l:=pushOld e p (show Old F R B from ⟨sr,sb,cv,fw⟩)
  have backward(G:Graph V)(x y:V):push G e.f x y→G (invF e.f eb x) (invF e.f eb y):=by classical simp [push,eb]
  exact ⟨_,_,l.1,l.2.1,l.2.2.1,l.2.2.2,cyclePull _ (invBij eb).1 (backward R) hn nr,cyclePull _ (invBij eb).1 (backward B) hs nb⟩
theorem optionInj {A B:Type}{f:A→B}(h:∀x y,f x=f y→x=y):∀x y,Option.map f x=Option.map f y→x=y:=by
  intro x y;cases x <;> cases y <;> simp;exact h _ _
theorem adjoinBack (G:Graph V)(e:Relabel V V)(b:Bijective e.f)(r:List V)(x y:Option V):
    adjoin (push G e.f) (r.map e.f) x y → adjoin G r (x.map (invF e.f b)) (y.map (invF e.f b)):=by
  have pull(z:V)(m:z∈r.map e.f):invF e.f b z∈r:=by obtain ⟨v,vm,rfl⟩:=List.mem_map.mp m;rwa [invf]
  cases x <;> cases y
  · exact id
  · exact pull _
  · exact pull _
  · classical simp [adjoin,push,b]
theorem attainsTransport{F D:Graph V}(iso:SameGraph F D){n s d:Nat}(hn:3≤n)(hs:3≤s)(f:Attains F n s d):Attains D n s d:=by
  obtain ⟨e,p⟩:=iso;obtain ⟨R,B,r,b,sr,sb,cv,fw,nd,len,nr,nb⟩:=f;let eb:Bijective e.f:=⟨e.inj,e.onto⟩
  have old:=pushOld e p (show Old F R B from ⟨sr,sb,cv,fw⟩)
  refine ⟨_,_,r.map e.f,b.map e.f,old.1,old.2.1,old.2.2.1,old.2.2.2,?_,?_,?_,?_⟩
  · rw [←List.map_append];exact mapDistinct e.inj nd
  · simpa using len
  · exact cyclePull _ (optionInj (invBij eb).1) (adjoinBack R e eb r) hn nr
  · exact cyclePull _ (optionInj (invBij eb).1) (adjoinBack B e eb b) hs nb
theorem eventTransport{F D:Graph V}(iso:SameGraph F D){n k d:Nat}(hn:3≤n)(hs:3≤2*k)(f:DegreeEvent F n k d):DegreeEvent D n k d:=
  ⟨feasibleTransport iso hn hs f.1,attainsTransport iso hn hs f.2.1,fun t a=>f.2.2 t (attainsTransport (sameSymm iso) hn hs a)⟩
#print axioms eventTransport
end A5.FiniteCheck
