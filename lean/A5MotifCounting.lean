import A5CanonicalMotifs
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem connectedOuterCap(K:Kind){G:Graph V}(sg:Simple G){E S:List V}(cl:ClosedRegion G E)(mod:Model K (OnSet G E) E)
  (width:E.length=K.width)(ns:S.Nodup)(c:ConnectedOn G S)(sub:S⊆E):S.length≤K.cap:=by
  cases K with
  | path=>exact Nat.le_trans (size_le ns sub) (Nat.le_of_eq width)
  | matching=>
    have co:ConnectedOn (OnSet G E) S:=by
      apply (connectedIff (simpleOnSet sg E) S).mpr
      intro x y xm ym;exact (walkCut (sub xm) cl ((connectedIff sg S).mp c x y xm ym)).2
    exact connectedMatchingCap (simpleOnSet sg _) mod.2.2.1 ns co
theorem cellExclusive(K:Kind)(m:Nat)(big:K.cap<m){X Y Z:List V}(nx:X.Nodup)(n:X.length=m+K.width)
  (yi:Y∈subs X K.width)(zi:Z∈subs X K.width){G:Graph V}
  (gy:OuterPiece (Model K) G (rest X Y) Y)(gz:OuterPiece (Model K) G (rest X Z) Z):Y=Z:=by
  classical
  let A:=rest X Y;let B:=rest X Z
  have ay:A.length=m:=by change (rest X Y).length=m;rw [restCard nx yi,n];omega
  have bz:B.length=m:=by change (rest X Z).length=m;rw [restCard nx zi,n];omega
  have na:A.Nodup:=nx.filter _;have nb:B.Nodup:=nx.filter _
  have closed:=splitClosed (fun x (mx:x∈B)=>(restIff.mp mx).2) gz.2.1
  have intersects:∃x,x∈A ∧ x∈B:=by
    apply Classical.byContradiction;intro no
    have az:A⊆Z:=by
      intro x mx;by_cases z:x∈Z;exact z
      exact False.elim (no ⟨x,mx,restIff.mpr ⟨(restIff.mp mx).1,z⟩⟩)
    have cap:=connectedOuterCap K gz.1 closed.2 gz.2.2.2 (subsSound zi).2 na gy.2.2.1 az
    omega
  obtain ⟨x,xa,xb⟩:=intersects
  have sub:A⊆B:=connectedSingleSide gy.1 gy.2.2.1 closed.1 xa xb
  have rev:=fullBySize na nb sub (ay.trans bz.symm)
  rw [←subsCanonical nx yi,←subsCanonical nx zi];apply List.filter_congr;intro v vx
  exact decide_eq_decide.mpr ⟨fun vy=>Classical.byContradiction (fun vz=>((restIff.mp (rev v (restIff.mpr ⟨vx,vz⟩))).2 vy)),
    fun vz=>Classical.byContradiction (fun vy=>(restIff.mp (sub (restIff.mpr ⟨vx,vy⟩))).2 vz)⟩
theorem outerFixedCell(K:Kind)(m:Nat)(hm:0<m){X Y:List V}(nx:X.Nodup)(sz:X.length=m+K.width)(yi:Y∈subs X K.width):
    ∃F:List (Graph V),F.Nodup ∧ F.length=ordinaryC m*3 ∧ ∀G,G∈F ↔ OuterPiece (Model K) G (rest X Y) Y:=by
  have card:(rest X Y).length=m:=by rw [restCard nx yi,sz];omega
  obtain ⟨B,nb,c,sp⟩:=motifFamily K Y ((subsSound yi).1.nodup nx) (subsSound yi).2
  obtain ⟨F,nf,len,eq⟩:=fixedProduct (Model K) (rest X Y) Y (nx.filter _) (by omega) (fun x v=>(restIff.mp v).2) B nb sp
  exact ⟨F,nf,by rwa [card,c] at len,eq⟩
theorem outerFixedCount(K:Kind)(m:Nat)(hm:2≤m)(big:K.cap<m){X:List V}(nx:X.Nodup)(sz:X.length=m+K.width):
    (activeWhere (fun G=>SlotKind K G (m+1)) X).length=binom (m+K.width) K.width*(ordinaryC m*3):=by
  classical
  let L:=subs X K.width
  let w:=fun y:{Y//Y∈L}=>outerFixedCell K m (by omega) nx sz y.property
  let f:=fun y:{Y//Y∈L}=>(w y).choose
  have nf(y:{Y//Y∈L}):(f y).Nodup:=(w y).choose_spec.1
  have card(y:{Y//Y∈L}):(f y).length=ordinaryC m*3:=(w y).choose_spec.2.1
  have eq(y:{Y//Y∈L})(G:Graph V):G∈f y ↔ OuterPiece (Model K) G (rest X y.val) y.val:=(w y).choose_spec.2.2 G
  let F:=L.attach.flatMap f
  have nF:F.Nodup:=by
    apply List.pairwise_flatMap.mpr;refine ⟨fun y _=>nf y,?_⟩;apply (attachUnique (subsNodup nx _)).imp
    intro y z ne G g D d same;subst D;exact ne (Subtype.ext (cellExclusive K m big nx sz y.property z.property ((eq y G).mp g) ((eq z G).mp d)))
  have lookup(G:Graph V):G∈F ↔ G∈activeWhere (fun G=>SlotKind K G (m+1)) X:=by
    rw [slotsOnSupport K m hm nx sz];constructor
    · intro v;obtain ⟨y,_,h⟩:=List.mem_flatMap.mp v;exact ⟨y.val,y.property,(eq y G).mp h⟩
    · rintro ⟨Y,my,p⟩;exact List.mem_flatMap.mpr ⟨⟨Y,my⟩,List.mem_attach ..,(eq _ G).mpr p⟩
  have z:=Nat.le_antisymm (size_le nF (fun G v=>(lookup G).mp v)) (size_le ((activeND X).filter _) (fun G v=>(lookup G).mpr v))
  rw [←z];change (L.attach.flatMap f).length=_;rw [flatLen];simp only [card,cartConst,List.length_attach];rw [subsCount,sz]
theorem outerGlobalCount(K:Kind)(H:Host V)(m:Nat)(hm:2≤m)(big:K.cap<m):
  countS (allGraphs H.all H.nd) (fun G=>SlotKind K G (m+1))=
    binom H.all.length (m+K.width)*(binom (m+K.width) K.width*(ordinaryC m*3)):=by
  apply countSupportFactor
  · intro G sg slot;have sz:=BShapeSizes H sg (m+1) (by omega);cases K with
    | path=>exact sz.1 slot
    | matching=>exact sz.2 slot
  · intro X xi;exact outerFixedCount K m hm big ((subsSound xi).1.nodup H.nd) (subsSound xi).2
#print axioms outerGlobalCount
end A5.Components
