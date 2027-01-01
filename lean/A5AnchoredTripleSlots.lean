import A5TripleDuo
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem threeAnchorIff{a:V}{l Y:List V}(nd:(a::l).Nodup):
    Y∈anchored a l 2 ↔ Y∈subs (a::l) 3 ∧ a∈Y:=by
  change Y∈(subs l 2).map (a::·) ↔ Y∈(subs l 2).map (a::·)++subs l 3 ∧ a∈Y
  constructor
  · intro m;obtain ⟨Z,_,e⟩:=List.mem_map.mp m;exact ⟨List.mem_append_left _ m,e ▸ List.mem_cons_self⟩
  · rintro ⟨m,anc⟩;rcases List.mem_append.mp m with h|h;exact h
    exact False.elim ((List.nodup_cons.mp nd).1 ((subsSound h).1.subset anc))
theorem complementTwin{X Y:List V}(nd:X.Nodup)(m:Y∈subs X 3):
  rest X (rest X Y)=Y:=by
  calc
    _ = X.filter (fun x=>decide (x∈Y)) := by
      apply List.filter_congr;intro x mx;apply decide_eq_decide.mpr;rw [restIff];simp [mx]
    _ = Y := subsCanonical nd m
theorem complementTriple{X Y:List V}(nd:X.Nodup)(sz:X.length=6)(m:Y∈subs X 3):
    rest X Y∈subs X 3:=by
  have z:(rest X Y).length=3:=by rw [restCard nd m,sz]
  rw [←z];exact subsFilter X (fun x=>decide (x∉Y))
theorem anchorsDuoIff{a:V}{l:List V}(nd:(a::l).Nodup)(sz:(a::l).length=6)(G:Graph V):
    G∈activeWhere (fun G=>PathSlot G 4) (a::l) ↔
    ∃Y,Y∈anchored a l 2 ∧ TripDuo G (rest (a::l) Y) Y:=by
  rw [show (fun G:Graph V=>PathSlot G 4)=(fun G=>SlotKind Kind.path G (3+1)) from rfl,slotsOnSupport Kind.path 3 (by decide) nd sz]
  change (∃Y,Y∈subs (a::l) 3 ∧ OuterPiece IsPthree G (rest (a::l) Y) Y) ↔ _
  constructor
  · rintro ⟨Y,m,p⟩;by_cases h:a∈Y
    · exact ⟨Y,(threeAnchorIff nd).mpr ⟨m,h⟩,.inl p⟩
    · have q:=complementTriple nd sz m
      have inc:a∈rest (a::l) Y:=restIff.mpr ⟨List.mem_cons_self,h⟩
      exact ⟨_,(threeAnchorIff nd).mpr ⟨q,inc⟩,.inr (by rw [complementTwin nd m];exact p)⟩
  · rintro ⟨Y,m,h⟩;have key:=((threeAnchorIff nd).mp m).1
    rcases h with p|p
    · exact ⟨Y,key,p⟩
    · exact ⟨_,complementTriple nd sz key,by rw [complementTwin nd key];exact p⟩
theorem uniqueAnchorTriple{a:V}{l Y Z:List V}(nd:(a::l).Nodup)(y:Y∈anchored a l 2)(z:Z∈anchored a l 2)
    {G:Graph V}(p:TripDuo G (rest (a::l) Y) Y)(q:TripDuo G (rest (a::l) Z) Z):Y=Z:=by
  obtain ⟨ys,ya⟩:=(threeAnchorIff nd).mp y;obtain ⟨zs,za⟩:=(threeAnchorIff nd).mp z
  obtain ⟨sg,_,_,yc⟩:=duoData p
  have cl:=(splitClosed (fun x (mx:x∈rest (a::l) Z)=>(restIff.mp mx).2) (duoData q).2.1).2
  have sub:Y⊆Z:=connectedSingleSide sg yc cl ya za
  have rev:=fullBySize ((subsSound ys).1.nodup nd) ((subsSound zs).1.nodup nd) sub ((subsSound ys).2.trans (subsSound zs).2.symm)
  rw [←subsCanonical nd ys,←subsCanonical nd zs];apply List.filter_congr;intro x _;exact decide_eq_decide.mpr ⟨fun m=>sub m,rev x⟩
theorem fixedDoubleThree(X:List V)(nx:X.Nodup)(sz:X.length=6):
    (activeWhere (fun G=>PathSlot G 4) X).length=150:=by
  classical
  cases X with
  | nil=>simp at sz
  | cons a l=>
    let L:=anchored a l 2
    have cell(y:{Y//Y∈L}):∃F:List (Graph V),F.Nodup ∧ F.length=15 ∧ ∀G,G∈F ↔ TripDuo G (rest (a::l) y.val) y.val:=by
      have key:=((threeAnchorIff nx).mp y.property).1
      apply fifteenDuo _ _ (nx.filter _) ((subsSound key).1.nodup nx) _ (subsSound key).2 (fun x m=>(restIff.mp m).2)
      change (rest (a::l) y.val).length=3;rw [restCard nx key,sz]
    let f:=fun y:{Y//Y∈L}=>(cell y).choose
    have eq(y:{Y//Y∈L})(G:Graph V):G∈f y ↔ TripDuo G (rest (a::l) y.val) y.val:=(cell y).choose_spec.2.2 G
    let F:=L.attach.flatMap f
    have nF:F.Nodup:=by
      apply List.pairwise_flatMap.mpr;refine ⟨fun y _=>(cell y).choose_spec.1,?_⟩;apply (attachUnique (anchoredNodup nx)).imp
      intro u v ne G g D d hit;subst D
      exact ne (Subtype.ext (uniqueAnchorTriple nx u.property v.property ((eq u G).mp g) ((eq v G).mp d)))
    have lookup(G:Graph V):G∈F ↔ G∈activeWhere (fun g=>PathSlot g 4) (a::l):=by
      rw [anchorsDuoIff nx sz];constructor
      · intro m;obtain ⟨y,_,p⟩:=List.mem_flatMap.mp m;exact ⟨y.val,y.property,(eq y _).mp p⟩
      · rintro ⟨Y,m,p⟩;exact List.mem_flatMap.mpr ⟨⟨Y,m⟩,List.mem_attach ..,(eq _ _).mpr p⟩
    have le:=Nat.le_antisymm (size_le nF (fun G t=>(lookup G).mp t)) (size_le ((activeND _).filter _) (fun G t=>(lookup G).mpr t))
    have val(y:{Y//Y∈L}):(f y).length=15:=(cell y).choose_spec.2.1
    rw [←le];change (L.attach.flatMap f).length=_;rw [flatLen];simp only [val,cartConst,List.length_attach,L,anchored,List.length_map,subsCount]
    have ll:l.length=5:=by simp only [List.length_cons] at sz;omega
    rw [ll];decide +kernel
#print axioms fixedDoubleThree
end A5.Components
