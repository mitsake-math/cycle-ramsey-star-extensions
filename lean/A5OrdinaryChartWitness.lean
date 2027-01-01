import A5OrdinaryCatalogBasis
namespace A5.FiniteCheck
open Equality Components
variable {V:Type} [DecidableEq V]
def OneCross(g:BGraph V)(U X:List V):Prop:=∀x,x∈X→∀i j,i∈U→j∈U→rel g x i→rel g x j→i=j
def BluePair(g:BGraph V)(U:List V)(c d:V):Prop:=∀i j,i∈U→j∈U→ComplementGraph (rel g) i j→Pair c d i j
theorem chartI {g:BGraph V}{n k:Nat}(sg:Simple (rel g))(hk:3≤k)(hn:2*k≤n)
    (p:Split V (n-1) (k-1))(c d:V)(one:OneCross g p.u p.x)(pair:BluePair g p.u c d)
    (how:(∀i j,i∈p.x→j∈p.x→¬ rel g i j) ∨ ∃r,∀x i,x∈p.x→i∈p.u→rel g x i→i=r):
    Ord (rel g) n (2*k):=by
  apply ordOfSafe (largeSafe (plainOld sg) hk hn ⟨p,one,.inl ⟨⟨c,d,pair⟩,?_⟩⟩)
  intro x y i j mx my mi mj rx ry walk
  rcases how with empty|⟨r,root⟩
  · have xy:x=y:=Walk.same (f:=id) (fun a b ed=>False.elim (empty a b ed.1 ed.2.1 ed.2.2)) walk
    subst y;exact one _ mx _ _ mi mj rx ry
  · exact (root _ _ mx mi rx).trans (root _ _ my mj ry).symm
theorem chartII {g:BGraph V}{n k:Nat}(sg:Simple (rel g))(hk:3≤k)(hn:2*k≤n)
    (p:Split V (n-1) (k-1))(z t c d:V)(one:OneCross g p.u p.x)(mz:z∈p.u)
    (no:∀x,x∈p.x→¬ComplementGraph (rel g) x z)
    (tip:∀i,i∈p.u→ComplementGraph (rel g) z i→i=t)
    (rest:∀i j,i∈p.u→j∈p.u→i≠z→j≠z→ComplementGraph (rel g) i j→Pair c d i j):
    Ord (rel g) n (2*k):=by
  apply ordOfSafe (largeSafe (plainOld sg) hk hn ⟨p,one,.inr ⟨z,mz,?_,⟨t,tip⟩,⟨c,d,rest⟩⟩⟩)
  rintro ⟨x,mx,e⟩;exact no x mx e
theorem chartT {g:BGraph V}{n k:Nat}(sg:Simple (rel g))(hk:1≤k)(odd:n%2=1)
    (p:Split V (2*k-1) (2*k-1))(c d:V)
    (pure:∀i j,(i∈p.u ↔ j∈p.u)→¬rel g i j)
    (cross:∀i j,i∈p.u→j∈p.x→ComplementGraph (rel g) i j→i=c ∧ j=d):
    Ord (rel g) n (2*k):=ordOfSafe (tSafe (plainOld sg) hk odd ⟨p,c,d,pure,cross⟩)
#print axioms chartI
#print axioms chartII
#print axioms chartT
end A5.FiniteCheck

