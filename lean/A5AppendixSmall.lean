import A5AppendixMax
namespace A5.App
variable {V:Type}
theorem pullStarFinite (H:Host V) {m n s d:Nat} (eq:H.all.length=m) (hn:3≤n) (hs:3≤s)
    (a:Attains (fun (_ _:Fin m)=>False) n s d) : Attains (fun (_ _:V)=>False) n s d:=by
  classical
  let u:=entry H.all (Nat.le_of_eq eq.symm)
  have inj:=entryInj H.nd (Nat.le_of_eq eq.symm)
  have onto (x:V):∃i:Fin m,u i=x:=by
    obtain ⟨i,b,e⟩:=List.getElem_of_mem (H.full x)
    exact ⟨⟨i,by omega⟩,e⟩
  let f v:=Classical.choose (onto v)
  have uf (v:V):u (f v)=v:=Classical.choose_spec (onto v)
  have fu (i:Fin m):f (u i)=i:=inj _ _ (uf _)
  have fi (x y:V) (e:f x=f y):x=y:=(uf x).symm.trans ((congrArg u e).trans (uf y))
  obtain ⟨R,B,r,b,sr,sb,co,wi,nd,len,nr,nb⟩:=a
  have optI (x y:Option V) (e:x.map f=y.map f):x=y:=by
    cases x with
    | none=>cases y with
      | none=>rfl
      | some b=>exact Option.noConfusion (show none=some (f b) from e)
    | some a=>cases y with
      | none=>exact Option.noConfusion (show some (f a)=none from e)
      | some b=>exact congrArg some (fi a b (Option.some.inj e))
  have edge (G:Graph (Fin m)) (l:List (Fin m)) (x y:Option V) :
      adjoin (fun x y=>G (f x) (f y)) (l.map u) x y → adjoin G l (x.map f) (y.map f):=by
    cases x <;> cases y <;> intro h <;> first | exact h | (obtain ⟨i,mi,rfl⟩:=List.mem_map.mp h;simpa [fu] using mi)
  refine ⟨fun x y=>R (f x) (f y),fun x y=>B (f x) (f y),r.map u,b.map u,
    ⟨fun x=>sr.1 _,fun _ _=>sr.2 _ _⟩,⟨fun x=>sb.1 _,fun _ _=>sb.2 _ _⟩,fun x y n=>co _ _ (fun e=>n (fi _ _ e)),fun x y=>wi _ _,?_,?_,?_,?_⟩
  · rw [←List.map_append];exact mapDistinct inj nd
  · simpa only [List.length_append,List.length_map] using len
  · rintro ⟨c⟩;exact nr (mapSimpleCycle (Option.map f) optI (edge R r) hn c)
  · rintro ⟨c⟩;exact nb (mapSimpleCycle (Option.map f) optI (edge B b) hs c)
theorem forgetStar {F:Graph V} {n s d:Nat} (hn:3≤n) (hs:3≤s) (x:Attains F n s d) : ∃R B, Safe F R B n s:=by
  obtain ⟨R,B,r,b,sr,sb,co,wi,_nd,_le,nr,nb⟩:=x
  exact ⟨R,B,sr,sb,co,wi,fun ⟨c⟩=>nr (mapSimpleCycle some (fun _ _ e=>Option.some.inj e) (fun _ _ e=>e) hn c),
    fun ⟨c⟩=>nb (mapSimpleCycle some (fun _ _ e=>Option.some.inj e) (fun _ _ e=>e) hs c)⟩
theorem appendixFiveC3 (H:Host V) (order:H.all.length=5) (F:Graph V):
    ((∃R B,Safe F R B 3 3) ↔ ∀x y,¬F x y) ∧
    Maximum (fun (_ _:V)=>False) 3 3 4 ∧ OrdinaryCritical 3 3 5:=by
  classical
  have a:=pullStarFinite H order (by decide) (by decide) pentAttains3
  refine ⟨⟨fun ⟨_,_,safe⟩=>emptyFiveC3 H safe (by omega),?_⟩,⟨a,?_⟩,pentagonRamsey3⟩
  · intro e;have h:F=(fun _ _=>False):=funext (fun i=>funext (fun j=>propext ⟨e i j,False.elim⟩))
    rw [h];exact forgetStar (by decide) (by decide) a
  · intro t act;apply fiveStarUpper H order (by decide) _ act
    intro G sg;apply ordinaryTriangleUpper (optionHost H) G sg
    change 6≤(none::H.all.map some).length;simp [order]
#print axioms appendixFiveC3
theorem appendixFiveC4 (H:Host V) (order:H.all.length=5) (F:Graph V):
    ((∃R B,Safe F R B 4 4) ↔ ∀x y,¬F x y) ∧
    Maximum (fun (_ _:V)=>False) 4 4 4 ∧ OrdinaryCritical 4 4 5:=by
  classical
  have a:=pullStarFinite H order (by decide) (by decide) pentAttains4
  refine ⟨⟨fun ⟨_,_,safe⟩=>emptyFiveC4 H safe (by omega),?_⟩,⟨a,?_⟩,pentagonRamsey4⟩
  · intro e;have h:F=(fun _ _=>False):=funext (fun i=>funext (fun j=>propext ⟨e i j,False.elim⟩))
    rw [h];exact forgetStar (by decide) (by decide) a
  · intro t act;apply fiveStarUpper H order (by decide) _ act
    intro G sg;apply ordinaryFourRamsey (optionHost H) G sg
    change 6≤(none::H.all.map some).length;simp [order]
#print axioms appendixFiveC4
end A5.App

