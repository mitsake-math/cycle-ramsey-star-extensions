import A5PointStabilizer
namespace A5.FiniteCheck
open Components Equality BridgeTree
theorem eachCapacity{A:Type}(L:List A)(u v:A→Nat)(lo:∀a,a∈L→u a≤v a)
    (eq:(L.map u).sum=(L.map v).sum):∀a,a∈L→v a=u a:=by
  induction L with
  | nil=>simp
  | cons a t ih=>
    have l:=lo a (by simp)
    have tail:=mapSumLe t u v (fun b m=>lo b (by simp [m]))
    simp only [List.map_cons,List.sum_cons] at eq
    have e:u a=v a:=by omega
    intro z m;rcases List.mem_cons.mp m with rfl|m
    · exact e.symm
    · exact ih (fun b bm=>lo b (by simp [bm])) (by omega) _ m
theorem ordinaryLowerExhaust(n k N:Nat)(L:List Entry)(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)(unique:L.Pairwise (NonIsomorphic N))
    (safe:∀p,p∈L→Ord (graphOf N p) n (2*k))(low:∀p,p∈L→p.2.2≤(orbitList (finiteHost N) (graphOf N p)).length)
    (total:(L.map (fun p=>p.2.2)).sum=allFormula n k 0):OrdinaryCatalogue n (2*k) N L:=by
  classical
  subst N;let H:=finiteHost (CriticalSize n k);let A:=toPlainGraphs (actualSafe H n (2*k))
  let cell(p:Entry):=orbitList H (graphOf (CriticalSize n k) p);let R:=L.flatMap cell
  have mem(p:Entry)(g:Graph (Fin (CriticalSize n k))):g∈cell p ↔ SameGraph (graphOf _ p) g:=inOrbit H (literalSimple ..) g
  have nd:R.Nodup:=by
    apply List.pairwise_flatMap.mpr;refine ⟨fun _ _=>orbitND H _,?_⟩
    apply unique.imp;intro p q sep x mx y my eq;subst y;exact sep (sameTrans ((mem ..).mp mx) (sameSymm ((mem ..).mp my)))
  have sub:R⊆A:=by
    intro G gm;obtain ⟨p,m,g⟩:=List.mem_flatMap.mp gm;exact (safeOrdSet ..).mpr (ordTransport ((mem ..).mp g) (by omega) (by omega) (safe _ m))
  have up:R.length≤A.length:=size_le nd sub
  have len:R.length=(L.map (fun p=>(cell p).length)).sum:=flatLen ..
  have a:A.length=allFormula n k 0:=ordTotal hk hn
  have lim: (L.map (fun p=>(cell p).length)).sum≤(L.map (fun p=>p.2.2)).sum:=by rwa [←len,total,←a]
  have each:=eachCapacity L _ (fun p=>(cell p).length) low (Nat.le_antisymm (mapSumLe L _ _ low) lim)
  exact ordinaryExhaust n k _ L hk hn rfl unique safe each total
#print axioms ordinaryLowerExhaust
end A5.FiniteCheck

