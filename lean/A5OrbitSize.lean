import A5OrbitAction
namespace A5.FiniteCheck
open Components Equality BridgeTree
variable {V:Type}[DecidableEq V]
noncomputable def orbitList(H:Host V)(G:Graph V):List (Graph V):=by
  classical exact (allGraphs H.all H.nd).filter (fun D=>decide (SameGraph G D))
omit [DecidableEq V] in
theorem sameSimple{G D:Graph V}(sg:Simple G)(iso:SameGraph G D):Simple D:=by
  obtain ⟨e,h⟩:=iso;constructor
  · intro x;obtain ⟨x,rfl⟩:=e.onto x;exact fun z=>sg.1 x ((h x x).mpr z)
  · intro x y;obtain ⟨x,rfl⟩:=e.onto x;obtain ⟨y,rfl⟩:=e.onto y;exact fun z=>(h y x).mp (sg.2 _ _ ((h x y).mpr z))
theorem inOrbit(H:Host V){G:Graph V}(sg:Simple G)(D:Graph V):D∈orbitList H G ↔ SameGraph G D:=by
  classical
  simp only [orbitList,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨(allGraphsIff H.nd _).mpr ⟨sameSimple sg h,fun i j _=>⟨H.full i,H.full j⟩⟩,h⟩⟩
theorem orbitND(H:Host V)(G:Graph V):(orbitList H G).Nodup:=by
  classical exact (allGraphsSize H.nd).1.filter _
theorem orbitStabilizer(H:Host V)(g:BGraph V)(sg:Simple (rel g)):
    (orbitList H (rel g)).length*substitutions H g g=fac H.all.length:=by
  let T:=orbitList H (rel g)
  have c:=countedPartition T (orbitND H _) Bijective (push (rel g)) (fun _=>substitutions H g g)
    (fun f b=>(inOrbit H sg _).mpr ⟨⟨f,b.1,b.2⟩,fun x y=>(pushRel _ _ b x y).symm⟩)
    (fun D d=>fiberSize H g sg ((inOrbit H sg D).mp d))
  rw [cartConst] at c;exact countedUnique c (allMaps H)
def weightTest(N:Nat)(p:List Nat×Nat×Nat):Bool:=
  let g:=fromBits N p.1;p.2.2*substitutions (finiteHost N) g g==fac N
theorem weightSound(N:Nat)(p:List Nat×Nat×Nat)(ok:weightTest N p=true):
    (orbitList (finiteHost N) (rel (fromBits N p.1))).length=p.2.2:=by
  let g:=fromBits N p.1;let H:=finiteHost N
  have fact:=orbitStabilizer H g (literalSimple ..)
  have w:p.2.2*substitutions H g g=fac N:=beq_iff_eq.mp ok
  have len:H.all.length=N:=by simp [H,finiteHost]
  rw [len] at fact
  have pos:0<substitutions H g g:=by
    apply Nat.pos_of_ne_zero;intro z;rw [z,Nat.mul_zero] at w;have v:=facPos N;omega
  exact Nat.eq_of_mul_eq_mul_right pos (fact.trans w.symm)
#print axioms orbitStabilizer
#print axioms weightSound
end A5.FiniteCheck
