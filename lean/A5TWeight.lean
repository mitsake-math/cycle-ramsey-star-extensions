import A5TMarkConstruction
namespace A5.TCount
variable {V:Type}
def block (x y:V):List (Mark V):=[⟨x,y,false⟩,⟨x,y,true⟩]
def row (x:V) (ys:List V):List (Mark V):=ys.flatMap (block x)
def allMarks (xs ys:List V):List (Option (Mark V)):=none::(xs.flatMap (fun x=>row x ys)).map some
def wt (w:Nat):Option (Mark V)→Nat
  |none=>1
  |some a=>if a.wild then w else 1
theorem memBlock (x y:V) (m:Mark V):m∈block x y ↔ m.u=x ∧ m.x=y:=by
  cases m with | mk u v b=>cases b <;> simp [block]
theorem memRow (x:V) (ys:List V) (m:Mark V):m∈row x ys ↔ m.u=x ∧ m.x∈ys:=by
  simp only [row,List.mem_flatMap,memBlock]
  constructor
  · rintro ⟨a,ma,mu,rfl⟩;exact ⟨mu,ma⟩
  · rintro ⟨mu,mx⟩;exact ⟨m.x,mx,mu,rfl⟩
theorem memSomeAllMarks (xs ys:List V) (m:Mark V):
    some m∈allMarks xs ys ↔ m.u∈xs ∧ m.x∈ys:=by
  simp only [allMarks,List.mem_cons,reduceCtorEq,false_or,List.mem_map,Option.some.injEq,exists_eq_right,List.mem_flatMap,memRow]
  constructor
  · rintro ⟨x,h,e,y⟩;exact ⟨e ▸ h,y⟩
  · rintro ⟨x,y⟩;exact ⟨m.u,x,rfl,y⟩
theorem allMarksNodup {xs ys:List V} (nx:xs.Nodup) (ny:ys.Nodup): (allMarks xs ys).Nodup:=by
  classical
  have each (x:V): (row x ys).Nodup:=by
    refine List.pairwise_flatMap.mpr ⟨fun y _=>by simp [block],?_⟩
    refine ny.imp (fun ne a ma b mb e=>ne ?_)
    exact ((memBlock _ _ _).mp ma).2.symm.trans (e ▸ ((memBlock _ _ _).mp mb).2)
  have core:(xs.flatMap (fun x=>row x ys)).Nodup:=by
    refine List.pairwise_flatMap.mpr ⟨fun x _=>each x,?_⟩
    refine nx.imp (fun ne a ma b mb e=>ne ?_)
    exact ((memRow _ _ _).mp ma).1.symm.trans (e ▸ ((memRow _ _ _).mp mb).1)
  exact List.nodup_cons.mpr ⟨by simp,mapDistinct (fun _ _ e=>Option.some.inj e) core⟩
private theorem appendSum (x y:List Nat):(x++y).sum=x.sum+y.sum:=by
  induction x with
  | nil=>simp
  | cons a l ih=>simp [ih,Nat.add_assoc]
theorem fixedWeight (w:Nat) (xs ys:List V) :
    ((allMarks xs ys).map (wt w)).sum=1+xs.length*(ys.length*(1+w)):=by
  have r (x:V): ((row x ys).map (fun m=>wt w (some m))).sum=ys.length*(1+w):=by
    induction ys with
    | nil=>simp [row]
    | cons a l ih=>
      change 1+(w+((row x l).map (fun m=>wt w (some m))).sum)= (l.length+1)*(1+w)
      rw [ih,Nat.add_mul,Nat.one_mul];omega
  have total:((xs.flatMap (fun x=>row x ys)).map (fun m=>wt w (some m))).sum=xs.length*(ys.length*(1+w)):=by
    induction xs with
    | nil=>simp [row]
    | cons a l ih=>
      simp only [List.flatMap_cons,List.map_append,appendSum,r,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  simpa only [allMarks,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,wt] using congrArg (1+·) total
theorem fixedTWeight {n k:Nat} (hk:1≤k) (odd:n%2=1) (p:Split V (2*k-1) (2*k-1)) (w:Nat) :
    let marks:=allMarks p.u p.x
    marks.Nodup ∧ (marks.map (wt w)).sum=1+(1+w)*((2*k-1)*(2*k-1)) ∧
    (∀e,e∈marks ↔ OK p e) ∧
    (∀e,e∈marks → Safe (isWild e) (red p e) (blue p e) n (2*k)) ∧
    (∀(F R B:Graph V) (t:TShape R B k),t.p=p → Old F R B →
      ∃e,e∈marks ∧ compatible p e R B ∧ ∀z,z∈marks → compatible p z R B → z=e):=by
  intro marks
  have mem (e:Option (Mark V)):e∈marks ↔ OK p e:=by
    cases e with | none=>simp [marks,allMarks,OK] | some m=>exact memSomeAllMarks _ _ m
  refine ⟨allMarksNodup p.nu p.nx,?_,mem,fun e me=>allMarksSafe hk odd p e ((mem e).mp me),?_⟩
  · rw [fixedWeight,p.lu,p.lx,Nat.mul_comm (1+w),Nat.mul_assoc]
  · intro F R B t ep o
    obtain ⟨e,ok,comp,uniq⟩:=encodeT o t
    subst p;exact ⟨e,(mem e).mpr ok,comp,fun z mz cz=>uniq z ((mem z).mp mz) cz⟩
#print axioms fixedTWeight
end A5.TCount

