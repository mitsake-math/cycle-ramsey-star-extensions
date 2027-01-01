import A5OrbitMaps
namespace A5.FiniteCheck
open Components Equality BridgeTree
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def EqualEdges(g h:BGraph V)(f:V→V):Prop:=∀x y,g x y=h (f x) (f y)
def agree(g h:BGraph V)(e f:V×V):Bool:=g e.1 f.1==h e.2 f.2
def allowIso(H:Host V)(g h:BGraph V)(P:List (V×V))(x y:V):Bool:=
  (degB H g x==degB H h y) && P.all (agree g h (x,y))
theorem chainField(H:Host V)(g h:BGraph V)(P Z:List (V×V)):
    chain (allowIso H g h) P Z ↔
    (∀e,e∈Z→degB H g e.1=degB H h e.2 ∧ ∀p,p∈P→agree g h e p=true) ∧
    Z.Pairwise (fun a b=>agree g h b a=true):=by
  induction Z generalizing P with
  | nil=>simp [chain]
  | cons z Z ih=>
    rcases z with ⟨a,b⟩
    simp only [chain,allowIso,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,ih,List.pairwise_cons,List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨⟨d,p⟩,q,nd⟩;exact ⟨⟨⟨d,p⟩,fun x m=>⟨(q x m).1,(q x m).2.2⟩⟩,fun x m=>(q x m).2.1,nd⟩
    · rintro ⟨⟨⟨d,p⟩,q⟩,j,nd⟩;exact ⟨⟨d,p⟩,⟨fun x m=>⟨(q x m).1,j x m,(q x m).2⟩,nd⟩⟩
theorem zipped(X:List V)(f:V→V):X.zip (X.map f)=X.map (fun x=>(x,f x)):=by
  induction X with|nil=>rfl|cons x X ih=>simp [ih]
theorem chainIsoIff(H:Host V)(g h:BGraph V)(sg:Simple (rel g))(sh:Simple (rel h))(X:List V)(full:∀x,x∈X)
    (f:V→V)(bij:Bijective f):chain (allowIso H g h) [] (X.zip (X.map f)) ↔ EqualEdges g h f:=by
  rw [chainField,zipped]
  have back {g:BGraph V}(s:Simple (rel g))(x y:V):g x y=g y x:=
    Bool.eq_iff_iff.mpr ⟨s.2 x y,s.2 y x⟩
  constructor
  · rintro ⟨_,pw⟩
    have q:List.Pairwise (fun x y=>agree g h (y,f y) (x,f x)=true) X:=List.pairwise_map.mp pw
    intro x y
    by_cases xy:x=y
    · subst y;have z:g x x=false:=Bool.eq_false_iff.mpr (sg.1 x)
      have v:h (f x) (f x)=false:=Bool.eq_false_iff.mpr (sh.1 _);rw [z,v]
    · obtain ⟨i,hi,ei⟩:=List.getElem_of_mem (full x);obtain ⟨j,hj,ej⟩:=List.getElem_of_mem (full y)
      have p(z w:V)(e:agree g h (z,f z) (w,f w)=true):g z w=h (f z) (f w):=beq_iff_eq.mp e
      by_cases lt:i<j
      · have ne:=List.pairwise_iff_getElem.mp q i j hi hj lt;rw [ei,ej] at ne
        exact (back sg x y).trans ((p y x ne).trans (back sh (f y) (f x)))
      · have gt:j<i:=by
          apply Classical.byContradiction;intro t
          have ij:i=j:=by omega
          subst j;exact xy (ei.symm.trans ej)
        have ne:=List.pairwise_iff_getElem.mp q j i hj hi gt;rw [ei,ej] at ne;exact p x y ne
  · intro eq
    let e:Relabel V V:=⟨f,bij.1,bij.2⟩
    have deg(x:V):degB H g x=degB H h (f x):=sumTransport H H e _ _ (fun y=>by change (if g x y then 1 else 0)=(if h (f x) (f y) then 1 else 0);rw [eq])
    constructor
    · intro q m;obtain ⟨x,_,rfl⟩:=List.mem_map.mp m;exact ⟨deg x,by simp⟩
    · apply List.pairwise_map.mpr;apply List.pairwise_of_forall;intro x y;exact beq_iff_eq.mpr (eq y x)
#print axioms chainIsoIff
end A5.FiniteCheck
