import A5FramedSlots
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem chooseKey{X E:List V}(nd:X.Nodup)(ne:E.Nodup)(sub:E⊆X):
  ∃Y,Y∈subs X E.length ∧ ∀x,x∈Y ↔ x∈E:=by
  let Y:=X.filter (fun x=>decide (x∈E))
  have eq(x:V):x∈Y ↔ x∈E:=by simp only [Y,List.mem_filter,decide_eq_true_eq];exact ⟨And.right,fun m=>⟨sub m,m⟩⟩
  have len:Y.length=E.length:=Nat.le_antisymm (size_le (show Y.Nodup from nd.filter _) (fun x m=>(eq x).mp m)) (size_le ne (fun x m=>(eq x).mpr m))
  exact ⟨Y,(by rw [←len];exact subsFilter X _),eq⟩
theorem restCard{X Y:List V}{i:Nat}(nd:X.Nodup)(m:Y∈subs X i):(rest X Y).length=X.length-i:=by
  have s:=cutLength X (fun x=>decide (x∈Y));rw [subsCanonical nd m,(subsSound m).2] at s
  have q:X.filter (fun x=> !decide (x∈Y))=rest X Y:=by simp [rest]
  rw [q] at s;omega
theorem slotsOnSupport(K:Kind)(m:Nat)(hm:2≤m){X:List V}(nd:X.Nodup)(sz:X.length=m+K.width)(G:Graph V):
  G∈activeWhere (fun g=>SlotKind K g (m+1)) X ↔ ∃Y,Y∈subs X K.width ∧ OuterPiece (Model K) G (rest X Y) Y:=by
  classical
  rw [activeWhereIff _ X nd];constructor
  · rintro ⟨s,su,ac,p⟩
    obtain ⟨a,b,c,d,fr,S,dn,len,ao,bo,cf,df,e,g,co,cl⟩:=(slotFrame K s _).mp p
    have l:S.length=m:=by omega
    have live(x:V):x∈X ↔ Names a b c d x ∨ x∈S:=by
      rw [←supportGraphIff su ac];simpa [Names,or_assoc] using twoSupport s dn (by omega) co e g cl x
    have ky:=frameKeys fr;let E:=keys K a b c d
    have sub:E⊆X:=fun x q=>(live x).mpr (.inl ((ky.2.2 x).mp q))
    obtain ⟨Y,my,em⟩:=chooseKey nd ky.1 sub
    have key:Y∈subs X K.width:=ky.2.1 ▸ my
    have eq(x:V):x∈Y ↔ Names a b c d x:=(em _).trans (ky.2.2 _)
    have so(x:V)(u:x∈S):¬Names a b c d x:=by
      rintro (v|v|v|v);exact ao (v ▸ u);exact bo (v ▸ u);exact cf (v ▸ u);exact df (v ▸ u)
    have restm(x:V):x∈S ↔ x∈rest X Y:=by
      rw [restIff,eq,live];exact ⟨fun v=>⟨.inr v,so x v⟩,fun v=>v.1.resolve_left v.2⟩
    have shape:=motifDescribe (G:=G) K ((subsSound key).1.nodup nd) (subsSound key).2 (fun x (v:x∈rest X Y)=>(restIff.mp v).2)
    exact ⟨Y,key,shape.mpr ⟨s,a,b,c,d,fr,eq,blockEdgesMove restm ⟨e,g,co,cl⟩⟩⟩
  · rintro ⟨Y,my,p⟩
    let S:=rest X Y;have dn:S.Nodup:=nd.filter _
    have ls:S.length=m:=by change (rest X Y).length=m;rw [restCard nd my,sz];omega
    have off(x:V)(xs:x∈S):x∉Y:=(restIff.mp xs).2
    obtain ⟨s,a,b,c,d,fr,eq,eb⟩:=(motifDescribe K ((subsSound my).1.nodup nd) (subsSound my).2 off).mp p
    have incl:Y⊆X:=(subsSound my).1.subset
    have live(x:V):Active G x ↔ x∈X:=by
      have t:=twoSupport s dn (by omega) eb.2.2.1 eb.1 eb.2.1 eb.2.2.2 x
      have z: Active G x ↔ Names a b c d x ∨ x∈S:=by simpa [Names,or_assoc] using t
      rw [z,←eq];constructor
      · intro m;exact m.elim (fun y=>incl y) (fun ss=>(restIff.mp ss).1)
      · intro xx;by_cases y:x∈Y;exact .inl y;exact .inr (restIff.mpr ⟨xx,y⟩)
    have ns(x:V)(nm:Names a b c d x):x∉S:=fun ss=>off x ss ((eq _).mpr nm)
    refine ⟨s,fun x y e=>⟨(live _).mp ⟨_,e⟩,(live _).mp ⟨_,s.2 _ _ e⟩⟩,fun x m=>(live x).mpr m,(slotFrame K s _).mpr ?_⟩
    exact ⟨a,b,c,d,fr,S,dn,by simpa using ls,ns _ (.inl rfl),ns _ (.inr (.inl rfl)),ns _ (.inr (.inr (.inl rfl))),ns _ (.inr (.inr (.inr rfl))),eb⟩
#print axioms slotsOnSupport
end A5.Components
