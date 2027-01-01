import A5OrientationUniqueness
namespace A5
set_option grind.warning false
variable {V:Type} [DecidableEq V]
theorem tPartSame {F R B:Graph V} {k:Nat} (o:Old F R B) (a b:TShape R B k) (hk:2≤k) {i j:V}
    (side:i∈a.p.u ↔ j∈a.p.u): (i∈b.p.u ↔ j∈b.p.u):=by
  classical
  have alternate (u v:V) (e:R u v):¬(u∈b.p.u ↔ v∈b.p.u):=fun same=>b.pure _ _ same e
  have both (u v w:V) (e1:R u w) (e2:R v w): (u∈b.p.u ↔ v∈b.p.u):=by
    have h:=alternate _ _ e1;have z:=alternate _ _ e2
    by_cases s:u∈b.p.u <;> by_cases t:v∈b.p.u <;> by_cases g:w∈b.p.u <;> simp_all
  by_cases mi:i∈a.p.u
  · have mj:=side.mp mi
    obtain ⟨w,mw,no⟩:=fresh (bans:=[a.d]) a.p.nx (by rw [a.p.lx];simp;omega)
    have get (v:V) (mem:v∈a.p.u):R v w:=by
      apply (o.2.2.1 v w (by rintro rfl;exact (a.p.mem v).mp mw mem)).resolve_right
      exact fun e=>no (by simp [(a.cross _ _ mem mw e).2])
    exact both i j w (get i mi) (get j mj)
  · have mj:j∉a.p.u:=fun h=>mi (side.mpr h)
    obtain ⟨w,mw,no⟩:=fresh (bans:=[a.c]) a.p.nu (by rw [a.p.lu];simp;omega)
    have get (v:V) (out:v∉a.p.u):R v w:=by
      apply o.1.2 _ _
      apply (o.2.2.1 w v (fun e=>out (e ▸ mw))).resolve_right
      exact fun e=>no (by simp [(a.cross _ _ mw ((a.p.mem _).mpr out) e).1])
    exact both i j w (get i mi) (get j mj)
theorem tPartitionUnique {F R B:Graph V} {k:Nat} (o:Old F R B) (a b:TShape R B k) (hk:2≤k):
    (∀v,v∈a.p.u ↔ v∈b.p.u) ∨ (∀v,v∈a.p.u ↔ v∈b.p.x):=by
  classical
  obtain ⟨i,mi⟩:=List.exists_mem_of_length_pos (l:=a.p.u) (by rw [a.p.lu];omega)
  have same (v:V): (v∈a.p.u ↔ (v∈b.p.u ↔ i∈b.p.u)):=by
    have h:(v∈a.p.u ↔ i∈a.p.u) ↔ (v∈b.p.u ↔ i∈b.p.u):=⟨tPartSame o a b hk,tPartSame o b a hk⟩
    simpa [mi] using h
  by_cases mem:i∈b.p.u
  · exact .inl (fun v=>by simpa [mem] using same v)
  · exact .inr (fun v=>by simpa [b.p.mem,mem] using same v)
theorem sTriangle {F R B:Graph V} {n k:Nat} (o:Old F R B) (a:Large R B n k) (long:6≤n) :
    Nonempty (Cycle R 3):=by
  classical
  obtain ⟨u,v,w,z,blue⟩:=twoInteriorEdges o.2.1 a
  obtain ⟨f,inj,ok⟩:=freshSlots a.p.u [u,w] a.p.nu 3 (by rw [a.p.lu];simp;omega)
  have edge (i j:Fin 3) (ne:i≠j):R (f i) (f j):=by
    apply (o.2.2.1 _ _ (fun e=>ne (inj _ _ e))).resolve_right
    intro h
    have m:=blue (f i) (f j) (ok i).1 (ok j).1 h
    have ni:= (ok i).2;have nj:=(ok j).2
    dsimp [Pair] at m;simp only [List.mem_cons,List.mem_singleton,not_or] at ni nj;grind
  apply closeChain (a:=f 0) (l:=[f 1,f 2]) (mapDistinct inj (by decide : ([0,1,2]:List (Fin 3)).Nodup)) rfl (Nat.le_refl 3)
  exact ⟨edge 0 1 (by decide),edge 1 2 (by decide),edge 2 0 (by decide)⟩
theorem sNotT {F R B:Graph V} {n k:Nat} (o:Old F R B) (a:Large R B n k) (long:6≤n) (b:TShape R B k) : False:=by
  classical
  obtain ⟨c⟩:=sTriangle o a long
  obtain ⟨v,mv⟩:=List.exists_mem_of_length_pos (l:=c.s) (by rw [c.len];decide)
  let f:=iterateStep c.next v
  obtain ⟨ret,_,_⟩:=cycleTrace c mv
  have ed (i:Nat):R (f i) (f (i+1)):=c.edge _ (traceInside c mv i)
  have ban (i j:Nat) (e:R (f i) (f j)):¬(f i∈b.p.u ↔ f j∈b.p.u):=fun h=>b.pure _ _ h e
  have e0:=ban 0 1 (ed 0);have e1:=ban 1 2 (ed 1)
  have e3:R (f 2) (f 3):=ed 2
  have eq:f 3=f 0:=ret
  have e2:=ban 2 0 (eq ▸ e3)
  by_cases h:f 0∈b.p.u <;> by_cases g:f 1∈b.p.u <;> by_cases j:f 2∈b.p.u <;> simp_all
#print axioms tPartitionUnique
#print axioms sNotT
end A5

