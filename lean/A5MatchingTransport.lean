import A5MatchingSecondForm
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V W:Type} [DecidableEq V] [DecidableEq W] {F:Graph V}{D:Graph W}{k:Nat}
inductive Role (k q:Nat) where
  | left (i:Fin k)
  | right (i:Fin k)
  | rest (i:Fin q)
structure Encoding (H:Host V)(M:MatchingSlots F k)(r:Nat) where
  eval:Role k r→V
  inj:∀a b,eval a=eval b → a=b
  onto:∀x,∃t,eval t=x
  left:∀i,eval (.left i)=M.left i
  right:∀i,eval (.right i)=M.right i
theorem encoding (H:Host V)(M:MatchingSlots F k){r:Nat}(sz:H.all.length=2*k+r):Nonempty (Encoding H M r):=by
  classical
  let T:=tips M (List.finRange k)
  have nT:T.Nodup:=ndTips M (finiteHost k).nd
  obtain ⟨U,nu,len,u⟩:=outside H nT
  have tl:T.length=2*k:=by simp [T,lenTips]
  have ul:U.length=r:=by omega
  let g:=entry U (Nat.le_of_eq ul.symm)
  have gi:=entryInj nu (Nat.le_of_eq ul.symm)
  have gm(i:Fin r):g i∈U:=List.getElem_mem ..
  have go(i:Fin r):g i∉T:=(u _).mp (gm i)
  have ml(i:Fin k):M.left i∈T:=(tipsMem M _ _).mpr ⟨i,(finiteHost k).full _,.inl rfl⟩
  have mr(i:Fin k):M.right i∈T:=(tipsMem M _ _).mpr ⟨i,(finiteHost k).full _,.inr rfl⟩
  let ev:Role k r→V | .left i=>M.left i | .right i=>M.right i | .rest i=>g i
  refine ⟨⟨ev,?_,?_,fun _=>rfl,fun _=>rfl⟩⟩
  · intro a b e;cases a with
    | left i=>cases b with
      | left j=>exact congrArg Role.left (M.linj _ _ e)
      | right j=>exact False.elim (M.dis i j e)
      | rest j=>exact False.elim (go j ((show M.left i=g j from e) ▸ ml i))
    | right i=>cases b with
      | left j=>exact False.elim (M.dis j i e.symm)
      | right j=>exact congrArg Role.right (M.rinj _ _ e)
      | rest j=>exact False.elim (go j ((show M.right i=g j from e) ▸ mr i))
    | rest i=>cases b with
      | left j=>exact False.elim (go i ((show M.left j=g i from e.symm) ▸ ml j))
      | right j=>exact False.elim (go i ((show M.right j=g i from e.symm) ▸ mr j))
      | rest j=>exact congrArg Role.rest (gi _ _ e)
  · intro x;by_cases t:x∈T
    · obtain ⟨i,_,a|b⟩:=(tipsMem M _ _).mp t
      · exact ⟨.left i,a.symm⟩
      · exact ⟨.right i,b.symm⟩
    obtain ⟨i,hi,e⟩:=List.getElem_of_mem ((u x).mpr t)
    exact ⟨.rest ⟨i,by omega⟩,e⟩

structure Relabel (V W:Type) where
  f:V→W
  inj:∀x y,f x=f y → x=y
  onto:∀y,∃x,f x=y
def Preserves (e:Relabel V W)(R:Graph V)(S:Graph W):Prop:=∀x y,R x y ↔ S (e.f x) (e.f y)
def SameTemplate (R B:Graph V)(S T:Graph W):Prop:=∃e:Relabel V W,Preserves e R S ∧ Preserves e B T
structure SlotChange (M:MatchingSlots F k)(N:MatchingSlots D k) extends Relabel V W where
  left:∀i,f (M.left i)=N.left i
  right:∀i,f (M.right i)=N.right i

theorem renameSlots (H:Host V)(H':Host W)(M:MatchingSlots F k)(N:MatchingSlots D k)
    (size:H.all.length=H'.all.length):Nonempty (SlotChange M N):=by
  classical
  have enough:=size_le (ndTips M (finiteHost k).nd) (w:=H.all) (fun x _=>H.full x)
  simp [lenTips,finiteHost] at enough
  let r:=H.all.length-2*k
  obtain ⟨a⟩:=encoding H M (r:=r) (by dsimp [r];omega)
  obtain ⟨b⟩:=encoding H' N (r:=r) (by dsimp [r];omega)
  let f(x:V):=b.eval (Classical.choose (a.onto x))
  have expand(t:Role k r):f (a.eval t)=b.eval t:=congrArg b.eval (a.inj _ _ (Classical.choose_spec (a.onto _)))
  refine ⟨⟨⟨f,?_,?_⟩,?_,?_⟩⟩
  · intro x y eq;obtain ⟨t,rfl⟩:=a.onto x;obtain ⟨u,rfl⟩:=a.onto y
    rw [expand,expand] at eq;exact congrArg a.eval (b.inj _ _ eq)
  · intro y;obtain ⟨t,rfl⟩:=b.onto y;exact ⟨a.eval t,expand t⟩
  · intro i;change f (M.left i)=N.left i;rw [←a.left i,expand,b.left]
  · intro i;change f (M.right i)=N.right i;rw [←a.right i,expand,b.right]

theorem preservePair (e:Relabel V W)(a b x y:V):Pair a b x y ↔ Pair (e.f a) (e.f b) (e.f x) (e.f y):=by
  have eq (x y:V):e.f x=e.f y ↔ x=y:=⟨e.inj x y,congrArg e.f⟩
  simp [Pair,eq]

theorem preserveMate {M:MatchingSlots F k}{N:MatchingSlots D k}(e:SlotChange M N)(x y:V):
    mate M x y ↔ mate N (e.f x) (e.f y):=by
  unfold mate
  apply exists_congr;intro i;rw [←e.left,←e.right];exact preservePair e.toRelabel _ _ _ _
#print axioms encoding
#print axioms renameSlots
#print axioms preserveMate
end A5.Equality
