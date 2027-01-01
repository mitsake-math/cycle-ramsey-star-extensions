import A5PlainGraphs
namespace A5.Components
open ColourWords TCount
variable {V:Type} [DecidableEq V]
noncomputable def allGraphs (u:List V)(nd:u.Nodup):List (Graph V):=toPlainGraphs (allT u nd)
theorem allGraphsIff {u:List V}(nd:u.Nodup)(G:Graph V):G∈allGraphs u nd ↔ Simple G ∧ Supported G u:=by
  constructor
  · intro h;obtain ⟨t,_,rfl⟩:=List.mem_map.mp h;exact ⟨t.sr,t.lr⟩
  · rintro ⟨sg,su⟩;let t:=liftPlain sg su
    exact List.mem_map.mpr ⟨t,pureListIff.mpr ⟨allMem nd t,liftIsPlain sg su⟩,rfl⟩
theorem allGraphsSize{u:List V}(nd:u.Nodup):(allGraphs u nd).Nodup ∧ (allGraphs u nd).length=2^(pairsN u.length):=by
  refine ⟨graphListND (allND nd),?_⟩
  exact (graphListLength _).trans (allWeight nd 0)
noncomputable def connectedGraphs (a:V)(l:List V)(nd:(a::l).Nodup):List (Graph V):=toPlainGraphs (connL a (a::l) nd)
theorem connectedGraphsIff(a:V)(l:List V)(nd:(a::l).Nodup)(G:Graph V):
    G∈connectedGraphs a l nd ↔ Simple G ∧ Supported G (a::l) ∧ ConnectedOn G (a::l):=by
  constructor
  · intro h;obtain ⟨t,m,rfl⟩:=List.mem_map.mp h
    have conn:=memConn.mp (pureListIff.mp m).1
    exact ⟨t.sr,t.lr,(connectedIff t.sr _).mpr (fun i j mi mj=>((conn i mi).flip t.sr).concat (conn j mj))⟩
  · rintro ⟨sg,su,co⟩;let t:=liftPlain sg su
    apply List.mem_map.mpr;refine ⟨t,pureListIff.mpr ⟨memConn.mpr ?_,liftIsPlain sg su⟩,rfl⟩
    intro x mx;exact (connectedIff sg _).mp co a x (List.mem_cons_self ..) mx
def ordinaryC(j:Nat):Nat:=scalar 0 j
theorem ordinaryConnectedCount(a:V)(l:List V)(nd:(a::l).Nodup):
   (connectedGraphs a l nd).Nodup ∧ (connectedGraphs a l nd).length=ordinaryC (l.length+1):=by
  refine ⟨graphListND connND,?_⟩
  exact (graphListLength _).trans (scalarCorrect 0 l.length a l rfl nd)
theorem ordinaryComponentRecurrence(j:Nat):ordinaryC (j+1)=2^(pairsN (j+1))-
    ((List.range j).map (fun i=>binom j i * ordinaryC (i+1)*2^(pairsN (j-i)))).sum:=by
  unfold ordinaryC;rw [scalar];simp [free]
#print axioms allGraphsSize
#print axioms allGraphsIff
#print axioms connectedGraphsIff
#print axioms ordinaryConnectedCount
#print axioms ordinaryComponentRecurrence
end A5.Components
