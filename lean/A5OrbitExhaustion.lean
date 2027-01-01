import A5OrbitDegreeTransport
import A5EightMinimalDegree
namespace A5.FiniteCheck
open Components Equality
abbrev Entry:=List Nat×Nat×Nat
def graphOf (N:Nat)(p:Entry):Graph (Fin N):=rel (fromBits N p.1)
structure CompleteCatalog(n k N:Nat)(L:List Entry):Prop where
  separate:L.Pairwise (NonIsomorphic N)
  weights:∀p,p∈L→(orbitList (finiteHost N) (graphOf N p)).length=p.2.2
  degree:∀p,p∈L→∀G,SameGraph (graphOf N p) G→DegreeEvent G n k p.2.1
  cover:∀G:Graph (Fin N),Simple G→(Feasible G n k ↔ ∃p,p∈L ∧ SameGraph (graphOf N p) G)
theorem exhaust(n k N:Nat)(L:List Entry)(hn:3≤n)(hs:3≤2*k)(distinct:L.Pairwise (NonIsomorphic N))
    (degrees:∀p,p∈L→DegreeEvent (graphOf N p) n k p.2.1)
    (weights:∀p,p∈L→(orbitList (finiteHost N) (graphOf N p)).length=p.2.2)
    (total:FeasibleCard n k N (L.map (fun p=>p.2.2)).sum):CompleteCatalog n k N L:=by
  classical
  let H:=finiteHost N
  let cell(p:Entry):=orbitList H (graphOf N p)
  let R:=L.flatMap cell
  let A:=(allGraphs H.all H.nd).filter (fun g=>decide (Feasible g n k))
  have cellMem(p:Entry)(g:Graph (Fin N)):g∈cell p ↔ SameGraph (graphOf N p) g:=inOrbit H (literalSimple ..) _
  have nr:R.Nodup:=by
    apply List.pairwise_flatMap.mpr;refine ⟨fun p _=>orbitND H _,?_⟩
    apply distinct.imp;intro p q sep i mi j mj eq;subst j
    exact sep (sameTrans ((cellMem ..).mp mi) (sameSymm ((cellMem ..).mp mj)))
  have incl:R⊆A:=by
    intro g gm;obtain ⟨p,pm,m⟩:=List.mem_flatMap.mp gm;have iso:=(cellMem ..).mp m
    have sg:=sameSimple (literalSimple N p.1) iso
    exact List.mem_filter.mpr ⟨(allGraphsIff ..).mpr ⟨sg,fun i j _=>⟨H.full i,H.full j⟩⟩,decide_eq_true (feasibleTransport iso hn hs (degrees p pm).1)⟩
  have size:R.length=A.length:=by
    rw [show R.length=(L.map (fun p=>(cell p).length)).sum from flatLen ..]
    have eq:L.map (fun p=>(cell p).length)=L.map (fun p=>p.2.2):=List.map_inj_left.mpr weights
    rw [eq];exact total.symm
  have perm:=permSameLength nr incl size
  refine ⟨distinct,weights,fun p pm G iso=>eventTransport iso hn hs (degrees p pm),?_⟩
  intro G sg;constructor
  · intro f
    have m:G∈A:=List.mem_filter.mpr ⟨(allGraphsIff ..).mpr ⟨sg,fun i j _=>⟨H.full i,H.full j⟩⟩,decide_eq_true f⟩
    obtain ⟨p,pm,gm⟩:=List.mem_flatMap.mp (perm.mem_iff.mpr m)
    exact ⟨p,pm,(cellMem ..).mp gm⟩
  · rintro ⟨p,m,i⟩;exact feasibleTransport i hn hs (degrees p m).1
#print axioms exhaust
end A5.FiniteCheck
