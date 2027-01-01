import A5FiniteGraphFlood
namespace A5.FiniteCheck
open Components
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem classCard {f h:V→V}(same:∀x y,f x=f y ↔ h x=h y)(l:List V):(Fib.labels f l).length=(Fib.labels h l).length:=by
  induction l with
  | nil=>rfl
  | cons a t ih=>
    have iff':f a∈Fib.labels f t ↔ h a∈Fib.labels h t:=by
      rw [Fib.labelsMem,Fib.labelsMem];exact exists_congr (fun x=>and_congr_right (fun _=>same _ _))
    by_cases m:f a∈Fib.labels f t
    · simp [Fib.labels,m,iff'.mp m,ih]
    · have n:h a∉Fib.labels h t:=fun z=>m (iff'.mpr z);simp [Fib.labels,m,n,ih]
def rank(H:Host V)(g:BGraph V):Nat:=H.all.length-(Fib.labels (rootLabel H g) H.all).length
theorem rankCorrect(H:Host V)(g:BGraph V)(sg:Simple (rel g)):rank H g=graphRank (rel g) H.all:=by
  classical
  simp only [rank,graphRank,classes,dif_pos sg];apply congrArg (H.all.length-·);apply classCard
  intro x y;exact (labelsTrue H g sg x y).trans ((classCorrect sg).2 x y).symm
def active(H:Host V)(g:BGraph V):List V:=H.all.filter fun x=>H.all.any (g x)
theorem activeIff(H:Host V)(g:BGraph V)(x:V):x∈active H g ↔ Active (rel g) x:=by
  simp only [active,List.mem_filter,List.any_eq_true,H.full x,true_and];constructor
  · rintro ⟨y,_,e⟩;exact ⟨y,e⟩
  · rintro ⟨y,e⟩;exact ⟨y,H.full y,e⟩
theorem activeEq(H:Host V)(g:BGraph V):active H g=supportKey H.all (rel g):=by
  classical
  unfold active supportKey;apply List.filter_congr;intro x _
  apply Bool.eq_iff_iff.mpr;simp only [List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨y,_,e⟩=>⟨y,e⟩,fun ⟨y,e⟩=>⟨y,H.full y,e⟩⟩
def cut(g:BGraph V)(a b:V):BGraph V:=fun x y=>g x y && decide (¬((x=a ∧ y=b) ∨ (x=b ∧ y=a)))
theorem cutRel(g:BGraph V)(a b:V):rel (cut g a b)=dropEdge (rel g) a b:=by
  funext x y;apply propext;simp only [rel,cut,dropEdge,Pair,Bool.and_eq_true,decide_eq_true_eq]
def isBridge(H:Host V)(g:BGraph V)(a b:V):Bool:=g a b && decide (b∉component H (cut g a b) a)
theorem isBridgeIff(H:Host V)(g:BGraph V)(sg:Simple (rel g))(a b:V):isBridge H g a b=true ↔ Bridge (rel g) a b:=by
  rw [bridgeIff sg];simp only [isBridge,Bool.and_eq_true,decide_eq_true_eq,componentIff,cutRel,rel]
def arcs(H:Host V)(g:BGraph V):List (V×V):=H.all.flatMap fun x=>(H.all.filter (g x)).map (fun y=>(x,y))
theorem arcIff(H:Host V)(g:BGraph V)(p:V×V):p∈arcs H g ↔ rel g p.1 p.2:=by
  rcases p with ⟨x,y⟩;simp [arcs,rel,H.full,Prod.ext_iff]
def connected(H:Host V)(g:BGraph V):List V→Bool
  | []=>true
  | x::s=>s.all (fun y=>decide (y∈component H g x))
theorem connectedCorrect(H:Host V)(g:BGraph V)(sg:Simple (rel g))(l:List V):
    connected H g l=true ↔ ConnectedOn (rel g) l:=by
  rw [connectedIff sg];cases l with
  | nil=>simp [connected]
  | cons x l=>
    simp only [connected,List.all_eq_true,decide_eq_true_eq,componentIff];constructor
    · intro test i j im jm
      have w(z:V)(zm:z∈x::l):Walk (rel g) x z:=(List.mem_cons.mp zm).elim (fun e=>e ▸ Walk.refl) (test _)
      exact ((w i im).flip sg).concat (w j jm)
    · exact fun q y m=>q x y (List.mem_cons_self ..) (List.mem_cons_of_mem x m)
#print axioms rankCorrect
#print axioms isBridgeIff
#print axioms connectedCorrect
end A5.FiniteCheck
