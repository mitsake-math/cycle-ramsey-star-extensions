import A5TEncoding
namespace A5.TCount
variable {V:Type}
theorem onSymm (a:Option (Mark V)) (x y:V):on a x y → on a y x:=by
  rintro ⟨a,rfl,h|h⟩
  · exact ⟨a,rfl,.inr ⟨h.2,h.1⟩⟩
  · exact ⟨a,rfl,.inl ⟨h.2,h.1⟩⟩
theorem wildSymm (a:Option (Mark V)) (x y:V):isWild a x y → isWild a y x:=by
  rintro ⟨a,rfl,w,h|h⟩
  · exact ⟨a,rfl,w,.inr ⟨h.2,h.1⟩⟩
  · exact ⟨a,rfl,w,.inl ⟨h.2,h.1⟩⟩
theorem blueSymm {q m:Nat} (p:Split V q m) (e:Option (Mark V)) (x y:V):blue p e x y → blue p e y x:=by
  rintro ⟨ne,h⟩;exact ⟨Ne.symm ne,h.elim (fun z=>.inl z.symm) (fun z=>.inr (onSymm _ _ _ z))⟩
theorem redSymm {q m:Nat} (p:Split V q m) (e:Option (Mark V)) (x y:V):red p e x y → red p e y x:=by
  rintro ⟨ne,h⟩
  exact ⟨fun z=>ne z.symm,h.elim (fun n=>.inl (fun e=>n (onSymm _ _ _ e))) (fun z=>.inr (wildSymm _ _ _ z))⟩
theorem compatibleOfCross {F R B:Graph V} {k:Nat} (o:Old F R B) (t:TShape R B k) (e:Option (Mark V)) (ok:OK t.p e)
    (enc:∀x y,x∈t.p.u → y∈t.p.x → (B x y ↔ ∃w:Bool,e=some ⟨x,y,w⟩) ∧ (B x y → (R x y ↔ e=some ⟨x,y,true⟩))):
    compatible t.p e R B:=by
  classical
  have side (x y:V) (same:x∈t.p.u ↔ y∈t.p.u):
      (R x y ↔ red t.p e x y) ∧ (B x y ↔ blue t.p e x y):=by
    have no:=t.pure x y same
    exact ⟨⟨fun h=>(no h).elim,fun h=>(h.1 same).elim⟩,
      ⟨fun h=>⟨fun h'=>(o.2.1.1 _ (h' ▸ h)),.inl same⟩,fun h=>(o.2.2.1 _ _ h.1).resolve_left no⟩⟩
  have cross (x y:V) (a:x∈t.p.u) (b:y∈t.p.x):
      (R x y ↔ red t.p e x y) ∧ (B x y ↔ blue t.p e x y):=by
    obtain ⟨be,re⟩:=enc x y a b
    have bl: B x y ↔ blue t.p e x y:=be.trans (blueMarked ok a b).symm
    refine ⟨?_,bl⟩
    by_cases has:B x y
    · exact (re has).trans (redMarked ok a b (be.mp has)).symm
    have no:¬on e x y:=fun z=>has (be.mpr ((onCross ok a b).mp z))
    have opp:¬(x∈t.p.u ↔ y∈t.p.u):=fun g=>(t.p.mem _).mp b (g.mp a)
    have r:R x y:=(o.2.2.1 _ _ (by rintro rfl;exact (t.p.mem _).mp b a)).resolve_right has
    exact ⟨fun _=>⟨opp,.inl no⟩,fun _=>r⟩
  have go (x y:V): (R x y ↔ red t.p e x y) ∧ (B x y ↔ blue t.p e x y):=by
    by_cases a:x∈t.p.u <;> by_cases b:y∈t.p.u
    · exact side _ _ (by simp [a,b])
    · exact cross _ _ a ((t.p.mem _).mpr b)
    · obtain ⟨rr,bb⟩:=cross _ _ b ((t.p.mem _).mpr a)
      exact ⟨⟨fun h=>redSymm _ _ _ _ (rr.mp (o.1.2 _ _ h)),fun h=>o.1.2 _ _ (rr.mpr (redSymm _ _ _ _ h))⟩,
        ⟨fun h=>blueSymm _ _ _ _ (bb.mp (o.2.1.2 _ _ h)),fun h=>o.2.1.2 _ _ (bb.mpr (blueSymm _ _ _ _ h))⟩⟩
    · exact side _ _ (by simp [a,b])
  exact ⟨fun x y=>(go x y).1,fun x y=>(go x y).2⟩

theorem encodeT {F R B:Graph V} {k:Nat} (o:Old F R B) (t:TShape R B k):
    ∃e:Option (Mark V),OK t.p e ∧ compatible t.p e R B ∧
      ∀z,OK t.p z → compatible t.p z R B → z=e:=by
  classical
  by_cases eg:∃x y,x∈t.p.u ∧ y∈t.p.x ∧ B x y
  · obtain ⟨x,y,mx,my,bl⟩:=eg
    let e:Mark V:=⟨x,y,decide (R x y)⟩
    have ok:OK t.p (some e):=⟨mx,my⟩
    have comp:compatible t.p (some e) R B:=by
      apply compatibleOfCross o t _ ok
      intro i j mi mj
      have eq (b:B i j):i=x ∧ j=y:=by
        have h1:=t.cross _ _ mi mj b;have h2:=t.cross _ _ mx my bl
        exact ⟨h1.1.trans h2.1.symm,h1.2.trans h2.2.symm⟩
      constructor
      · constructor
        · intro h;obtain ⟨rfl,rfl⟩:=eq h;exact ⟨_,rfl⟩
        · rintro ⟨w,eq⟩;have h:=Option.some.inj eq
          have h1:=congrArg Mark.u h;have h2:=congrArg Mark.x h
          change x=i at h1;change y=j at h2;simpa [←h1,←h2] using bl
      · intro h;obtain ⟨rfl,rfl⟩:=eq h;simp [e]
    exact ⟨some e,ok,comp,fun z oz cz=>sameEncoding t.p oz ok cz comp⟩
  · have comp:compatible t.p none R B:=by
      apply compatibleOfCross o t _ (show OK t.p none from trivial)
      intro i j mi mj
      have no:¬B i j:=fun b=>eg ⟨i,j,mi,mj,b⟩
      simp [no]
    exact ⟨none,trivial,comp,fun z oz cz=>sameEncoding t.p oz (show OK t.p none from trivial) cz comp⟩
#print axioms encodeT
end A5.TCount

