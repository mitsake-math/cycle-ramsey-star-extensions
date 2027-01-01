import A5FiniteGraphFields
namespace A5.FiniteCheck
open Components
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem simpCut (g:BGraph V)(sg:Simple (rel g))(a b:V):Simple (rel (cut g a b)):=by
  rw [cutRel];exact BridgeTree.simpleDrop sg a b
theorem actualSupport(H:Host V)(g:BGraph V)(sg:Simple (rel g)):Supported (rel g) (active H g):=
  fun i j e=>⟨(activeIff ..).mpr ⟨j,e⟩,(activeIff ..).mpr ⟨i,sg.2 _ _ e⟩⟩
def core(H:Host V)(g:BGraph V)(k:Nat):Bool:=(active H g).length==k && connected H g (active H g)
theorem coreData(H:Host V)(g:BGraph V)(sg:Simple (rel g)){k:Nat}(p:core H g k=true):
    (active H g).Nodup ∧ (active H g).length=k ∧ Supported (rel g) (active H g) ∧ ConnectedOn (rel g) (active H g):=by
  simp only [core,Bool.and_eq_true,beq_iff_eq,connectedCorrect H g sg] at p
  exact ⟨H.nd.filter _,p.1,actualSupport H g sg,p.2⟩
theorem coreOfList(H:Host V)(g:BGraph V)(sg:Simple (rel g)){k:Nat}(sz:2≤k){l:List V}
    (nd:l.Nodup)(le:l.length=k)(su:Supported (rel g) l)(co:ConnectedOn (rel g) l):
    core H g k=true ∧ ∀x,x∈active H g ↔ x∈l:=by
  have m(x:V):x∈active H g ↔ x∈l:=(activeIff ..).trans (supportGraphIff su (connectedNoIsolated sg nd (by omega) co) x)
  have a:=(H.nd.filter (fun x=>H.all.any (g x)))
  have len:(active H g).length=l.length:=Nat.le_antisymm (size_le a (fun x h=>(m x).mp h)) (size_le nd (fun x h=>(m x).mpr h))
  have c:ConnectedOn (rel g) (active H g):=fun f inv i j mi mj=>co f inv i j ((m i).mp mi) ((m j).mp mj)
  simp only [core,Bool.and_eq_true,beq_iff_eq,connectedCorrect H g sg]
  exact ⟨⟨len.trans le,c⟩,m⟩
def checkA(H:Host V)(g:BGraph V)(k:Nat):Bool:=(arcs H g).any fun p=>isBridge H g p.1 p.2 && core H (cut g p.1 p.2) k
theorem checkAIff(H:Host V)(g:BGraph V)(sg:Simple (rel g)){k:Nat}(sz:2≤k):checkA H g k=true ↔ TestA (rel g) k:=by
  simp only [checkA,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,_,br,c⟩
    obtain ⟨nd,le,su,co⟩:=coreData H _ (simpCut g sg a b) c
    rw [cutRel] at su co
    exact ⟨a,b,_,(isBridgeIff H g sg a b).mp br,nd,le,su,co⟩
  · rintro ⟨a,b,l,br,nd,le,su,co⟩
    rw [←cutRel] at su co
    exact ⟨(a,b),(arcIff ..).mpr br.1,(isBridgeIff H g sg a b).mpr br,(coreOfList H _ (simpCut g sg a b) sz nd le su co).1⟩
def checkPair(H:Host V)(g:BGraph V)(k:Nat)(e f:V×V):Bool:=
  let R:=cut (cut g e.1 e.2) f.1 f.2
  let L:=active H R
  decide (e.1≠f.1 ∧ e.1≠f.2) && decide (e.1∉L ∧ e.2∉L ∧ f.1∉L ∧ f.2∉L) && core H R (k-1)
def checkB(H:Host V)(g:BGraph V)(k:Nat):Bool:=let E:=arcs H g;E.any fun e=>E.any fun f=>checkPair H g k e f
theorem checkBIff(H:Host V)(g:BGraph V)(sg:Simple (rel g)){k:Nat}(sz:3≤k):checkB H g k=true ↔ TestB (rel g) k:=by
  simp only [checkB,List.any_eq_true,checkPair,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z,t⟩,me,⟨d,e⟩,mf,⟨⟨zd,ze⟩,zo,toff,doff,eo⟩,cr⟩
    obtain ⟨nd,le,su,co⟩:=coreData H _ (simpCut _ (simpCut g sg z t) d e) cr
    rw [cutRel,cutRel] at su co
    exact ⟨z,t,d,e,_,nd,le,zo,toff,doff,eo,zd,ze,(arcIff ..).mp me,(arcIff ..).mp mf,su,co⟩
  · rintro ⟨z,t,d,e,S,nd,le,zo,toff,doff,eo,zd,ze,me,mf,su,co⟩
    rw [←cutRel,←cutRel] at su co
    obtain ⟨cr,m⟩:=coreOfList H _ (simpCut _ (simpCut g sg z t) d e) (by omega) nd le su co
    exact ⟨(z,t),(arcIff ..).mpr me,(d,e),(arcIff ..).mpr mf,⟨⟨zd,ze⟩,fun h=>zo ((m _).mp h),fun h=>toff ((m _).mp h),fun h=>doff ((m _).mp h),fun h=>eo ((m _).mp h)⟩,cr⟩
#print axioms checkAIff
#print axioms checkBIff
end A5.FiniteCheck
