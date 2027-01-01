import A5CompleteOrbitCatalogues
import A5PaperPolynomial
namespace A5.FiniteCheck
open Components Equality
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def Ord (G:Graph V)(n s:Nat):Prop:=Simple G ∧ ¬Nonempty (Cycle G n) ∧ ¬Nonempty (Cycle (ComplementGraph G) s)
def emptyG:Graph V:=fun _ _=>False
theorem plainOld{G:Graph V}(sg:Simple G):Old emptyG G (ComplementGraph G):=by
  refine ⟨sg,⟨fun x h=>h.1 rfl,fun x y e=>⟨Ne.symm e.1,fun h=>e.2 (sg.2 _ _ h)⟩⟩,?_,?_⟩
  · intro x y ne;exact (Classical.em (G x y)).elim Or.inl (fun q=>.inr ⟨ne,q⟩)
  · intro x y;exact ⟨False.elim,fun h=>h.2.2 h.1⟩
theorem ordOfSafe {G:Graph V}{n s:Nat}(h:Safe emptyG G (ComplementGraph G) n s):Ord G n s:=⟨h.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
theorem ordTransport{G D:Graph V}(iso:SameGraph G D){n s:Nat}(hn:3≤n)(hs:3≤s)(ord:Ord G n s):Ord D n s:=by
  obtain ⟨e,p⟩:=sameSymm iso
  have sg:=sameSimple ord.1 iso
  refine ⟨sg,cyclePull e.f e.inj (fun x y=>(p x y).mp) hn ord.2.1,?_⟩
  exact cyclePull e.f e.inj (fun x y h=>⟨fun eq=>h.1 (e.inj _ _ eq),fun g=>h.2 ((p x y).mpr g)⟩) hs ord.2.2
theorem safeOrdSet(H:Host V)(n s:Nat)(G:Graph V):
    G∈toPlainGraphs (actualSafe H n s) ↔ Ord G n s:=by
  classical
  constructor
  · intro m;obtain ⟨t,z,rfl⟩:=List.mem_map.mp m
    obtain ⟨ok,pl⟩:=pureListIff.mp z;have sf:=(actualSafeIff ..).mp ok
    have b:t.blue=ComplementGraph t.red:=by
      funext x y;apply propext;constructor
      · intro be;exact ⟨fun e=>t.sb.1 _ (e ▸ be),fun re=>pl x y ⟨re,be⟩⟩
      · intro q;exact (t.covers x y (H.full _) (H.full _) q.1).resolve_left q.2
    exact ⟨t.sr,sf.2.2.2.2.1,b ▸ sf.2.2.2.2.2⟩
  · rintro ⟨sg,nr,nb⟩
    let t:=liftPlain sg (fun x y (_:G x y)=>⟨H.full x,H.full y⟩)
    have b:t.blue=ComplementGraph G:=by funext x y;apply propext;change x∈H.all ∧ y∈H.all ∧ x≠y ∧ ¬G x y ↔ _;simp [H.full,ComplementGraph]
    have old: Old t.wild t.red t.blue:=⟨t.sr,t.sb,fun x y ne=>t.covers x y (H.full _) (H.full _) ne,fun _ _=>Iff.rfl⟩
    have s:Safe t.wild t.red t.blue n s:=⟨old.1,old.2.1,old.2.2.1,old.2.2.2,nr,b.symm ▸ nb⟩
    exact List.mem_map.mpr ⟨t,pureListIff.mpr ⟨(actualSafeIff ..).mpr s,liftIsPlain sg (fun x y (_:G x y)=>⟨H.full x,H.full y⟩)⟩,rfl⟩
theorem ordTotal{n k:Nat}(hk:3≤k)(hn:2*k≤n):
    let H:=finiteHost (CriticalSize n k)
    (toPlainGraphs (actualSafe H n (2*k))).length=allFormula n k 0:=(graphListLength _).trans (paperPolynomial hk hn 0)
structure OrdinaryCatalogue(n s N:Nat)(L:List Entry):Prop where
  separate:L.Pairwise (NonIsomorphic N)
  weights:∀p,p∈L→(orbitList (finiteHost N) (graphOf N p)).length=p.2.2
  cover:∀G:Graph (Fin N),Ord G n s ↔ ∃p,p∈L ∧ SameGraph (graphOf N p) G
theorem ordinaryExhaust(n k N:Nat)(L:List Entry)(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)(unique:L.Pairwise (NonIsomorphic N))
    (safe:∀p,p∈L→Ord (graphOf N p) n (2*k))(w:∀p,p∈L→(orbitList (finiteHost N) (graphOf N p)).length=p.2.2)
    (t:(L.map (fun p=>p.2.2)).sum=allFormula n k 0):OrdinaryCatalogue n (2*k) N L:=by
  subst N;let H:=finiteHost (CriticalSize n k);let A:=toPlainGraphs (actualSafe H n (2*k))
  let cell(p:Entry):=orbitList H (graphOf (CriticalSize n k) p);let R:=L.flatMap cell
  have mem(p:Entry)(g:Graph (Fin (CriticalSize n k))):g∈cell p ↔ SameGraph (graphOf _ p) g:=inOrbit H (literalSimple ..) g
  have nd:R.Nodup:=by
    apply List.pairwise_flatMap.mpr;refine ⟨fun _ _=>orbitND H _,?_⟩
    apply unique.imp;intro p q sep x mx y my eq;subst y;exact sep (sameTrans ((mem ..).mp mx) (sameSymm ((mem ..).mp my)))
  have sub:R⊆A:=by
    intro G gm;obtain ⟨p,m,g⟩:=List.mem_flatMap.mp gm;exact (safeOrdSet ..).mpr (ordTransport ((mem ..).mp g) (by omega) (by omega) (safe _ m))
  have size:R.length=A.length:=by
    rw [show R.length=(L.map (fun p=>(cell p).length)).sum from flatLen ..,List.map_inj_left.mpr (show ∀p,p∈L → (cell p).length=p.2.2 from w)]
    exact t.trans (ordTotal hk hn).symm
  have eq:=permSameLength nd sub size;refine ⟨unique,w,?_⟩;intro G;constructor
  · intro f;obtain ⟨p,pm,g⟩:=List.mem_flatMap.mp (eq.mem_iff.mpr ((safeOrdSet ..).mpr f));exact ⟨p,pm,(mem ..).mp g⟩
  · rintro ⟨p,pm,g⟩;exact ordTransport g (by omega) (by omega) (safe p pm)
#print axioms safeOrdSet
#print axioms ordinaryExhaust
end A5.FiniteCheck
