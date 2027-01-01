import A5AppendixQuadrilateral
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {F:Graph V} {k:Nat}
def endpoint (M:MatchingSlots F k)(i:Fin k)(x:V):Prop:=x=M.left i ∨ x=M.right i
theorem idxUnique (M:MatchingSlots F k){i j:Fin k}{x:V}(a:endpoint M i x)(b:endpoint M j x):i=j:=by
  rcases a with a|a <;> rcases b with b|b
  · exact M.linj _ _ (a.symm.trans b)
  · exact False.elim (M.dis i j (a.symm.trans b))
  · exact False.elim (M.dis j i (b.symm.trans a))
  · exact M.rinj _ _ (a.symm.trans b)
def inner {q m:Nat}(p:Split V q m)(M:MatchingSlots F k)(i:Fin k):Prop:=M.left i∈p.u ∧ M.right i∈p.u

structure MSpread {q:Nat}(p:Split V q (k-1))(M:MatchingSlots F k) where
  core:Fin k
  coreIn:inner p M core
  oriented:∀i,i≠core → (M.left i∈p.x ∧ M.right i∈p.u) ∨ (M.right i∈p.x ∧ M.left i∈p.u)
  covers:∀x,x∈p.x → ∃i,i≠core ∧ endpoint M i x

theorem spread {q:Nat}(p:Split V q (k-1))(hk:1≤k)(M:MatchingSlots F k)
    (one:∀i j,inner p M i → inner p M j → i=j): Nonempty (MSpread p M):=by
  classical
  let f (i:Fin k):Option V:=if M.left i∈p.u then (if M.right i∈p.u then none else some (M.right i)) else some (M.left i)
  have nf (i:Fin k):f i=none ↔ inner p M i:=by by_cases l:M.left i∈p.u <;> by_cases r:M.right i∈p.u <;> simp [f,inner,l,r]
  have someF (i:Fin k)(z:V)(e:f i=some z):endpoint M i z ∧ z∈p.x:=by
    by_cases ll:M.left i∈p.u
    · by_cases rr:M.right i∈p.u
      · simp [f,ll,rr] at e
      · have h:M.right i=z:=by simpa [f,ll,rr] using e
        exact ⟨.inr h.symm,h ▸ ((p.mem _).mpr rr)⟩
    · have h:M.left i=z:=by simpa [f,ll] using e
      exact ⟨.inl h.symm,h ▸ ((p.mem _).mpr ll)⟩
  have inj(i j:Fin k)(e:f i=f j):i=j:=by
    cases q:f i with
    | none=>exact one _ _ ((nf i).mp q) ((nf j).mp (e.symm.trans q))
    | some z=>exact idxUnique M (someF _ _ q).1 (someF _ _ (e.symm.trans q)).1
  let L:=none::p.x.map some
  have nd:L.Nodup:=List.nodup_cons.mpr ⟨by simp,mapDistinct (fun _ _ e=>Option.some.inj e) p.nx⟩

  have fm (i:Fin k):f i∈L:=by
    cases e:f i with
    | none=>exact List.mem_cons_self ..
    | some z=>simp [L,(someF i z e).2]
  have all:=fullBySize (mapDistinct inj (finiteHost k).nd) nd (fun _ a=>by obtain ⟨i,_,rfl⟩:=List.mem_map.mp a;exact fm i)
    (by simp [L,p.lx,finiteHost,List.length_finRange];omega)
  obtain ⟨t,_,hit⟩:=List.mem_map.mp (all none (List.mem_cons_self ..))
  have ti:inner p M t:=(nf t).mp hit
  have onto(x:V)(mem:x∈p.x):∃i:Fin k,f i=some x:=by
    obtain ⟨i,_,eq⟩:=List.mem_map.mp (all (some x) (by simp [L,mem]));exact ⟨i,eq⟩
  refine ⟨⟨t,ti,?_,?_⟩⟩
  · intro i it
    by_cases lu:M.left i∈p.u
    · exact .inr ⟨(p.mem _).mpr (fun ru=>it (one i t ⟨lu,ru⟩ ti)),lu⟩
    have lx: M.left i∈p.x:=(p.mem _).mpr lu
    refine .inl ⟨lx,?_⟩
    apply Classical.byContradiction;intro ru
    obtain ⟨j,hj⟩:=onto (M.right i) ((p.mem _).mpr ru)
    have ij:=idxUnique M (i:=i) (j:=j) (x:=M.right i) (.inr rfl) (someF _ _ hj).1
    subst j;simp [f,lu,M.dis i i] at hj
  · intro x m;obtain ⟨i,hi⟩:=onto x m
    exact ⟨i,fun e=>by subst i;rw [hit] at hi;contradiction,(someF _ _ hi).1⟩

theorem firstSpread {R B:Graph V}{q:Nat}(p:Split V q (k-1))(hk:1≤k)(M:MatchingSlots F k)
    (o:Old F R B)(typ:TypeI R B p):Nonempty (MSpread p M):=by
  obtain ⟨a,b,ed⟩:=typ.1
  apply spread p hk M
  intro i j ii jj
  have e (i:Fin k)(h:inner p M i):endpoint M i a:=by
    have w:=ed _ _ h.1 h.2 ((o.2.2.2 _ _).mp (M.edge i)).2
    exact w.elim (fun ⟨z,_⟩=>.inl z.symm) (fun ⟨_,z⟩=>.inr z.symm)
  exact idxUnique M (e i ii) (e j jj)
#print axioms spread
#print axioms firstSpread
end A5.Equality
