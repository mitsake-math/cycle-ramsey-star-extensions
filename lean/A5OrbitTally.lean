import A5OrbitIsomorphism
namespace A5.FiniteCheck
open Components Equality BridgeTree
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def blank(H:Host V)(g:BGraph V)(x:V):Bool:=H.all.all fun y=> !(g x y)
theorem blankIff(H:Host V)(g:BGraph V)(x:V):blank H g x=true ↔ ∀y,g x y=false:=by
  simp [blank,List.all_eq_true,H.full]
theorem blankDeg(H:Host V)(g:BGraph V){x:V}(b:blank H g x=true):degB H g x=0:=by
  unfold degB sumOn
  have h:(H.all.map (fun y=>if g x y then 1 else 0))=H.all.map (fun _=>0):=List.map_inj_left.mpr (fun y _=>by simp [(blankIff ..).mp b y])
  rw [h,cartConst,Nat.mul_zero]
theorem allowBlank(H:Host V)(g h:BGraph V){x y:V}(xx:blank H g x=true)(yy:blank H h y=true)(P:List (V×V)):
    allowIso H g h P x y=true:=by
  simp only [allowIso,blankDeg H g xx,blankDeg H h yy,beq_self_eq_true,Bool.true_and,List.all_eq_true]
  intro p _;simp [agree,(blankIff ..).mp xx p.1,(blankIff ..).mp yy p.2]
def tally(H:Host V)(g h:BGraph V):(X:List V)→List V→List (V×V)→Nat
  | [],Y,_=>if Y.isEmpty then 1 else 0
  | x::X,Y,P=>
    if (x::X).all (blank H g) && Y.all (blank H h) then fac (X.length+1)
    else ((Y.filter (allowIso H g h P x)).map (fun y=>tally H g h X (Y.erase y) ((x,y)::P))).sum
theorem tallyCorrect(H:Host V)(g h:BGraph V)(X Y:List V)(ny:Y.Nodup)(len:X.length=Y.length)(P:List (V×V)):
    tally H g h X Y P=(words (allowIso H g h) X Y P).length:=by
  induction X generalizing P Y with
  | nil=>cases Y <;> simp [tally,words]
  | cons x X ih=>
    rw [tally];split
    next c=>
      have z:(x::X).all (blank H g)=true ∧ Y.all (blank H h)=true:=by simpa only [Bool.and_eq_true] using c
      symm;apply wordsFree _ _ _ ny len _
      intro p a b am bm;exact allowBlank H g h (List.all_eq_true.mp z.1 a am) (List.all_eq_true.mp z.2 b bm) p
    next _=>
      simp only [words,flatLen,List.length_map];apply congrArg List.sum;apply List.map_inj_left.mpr
      intro y ym;have my:=(List.mem_filter.mp ym).1
      exact ih _ (ny.erase y) (by rw [List.length_erase_of_mem my,←len];simp) _
def schedule(H:Host V)(g:BGraph V):List V:=H.all.filter (fun x=> !blank H g x) ++ H.all.filter (blank H g)
theorem schedulePerm(H:Host V)(g:BGraph V):(schedule H g).Perm H.all:=by
  have z:=List.filter_append_perm (fun x=> !blank H g x) H.all;simpa [schedule] using z
def substitutions(H:Host V)(g h:BGraph V):Nat:=tally H g h (schedule H g) H.all []
theorem substitutionCount(H:Host V)(g h:BGraph V)(sg:Simple (rel g))(sh:Simple (rel h)):
    Counted (fun f=>Bijective f ∧ EqualEdges g h f) (substitutions H g h):=by
  have p:=schedulePerm H g;rw [substitutions,tallyCorrect H g h _ _ H.nd p.length_eq]
  exact countMaps H _ p _ _ (fun f b=>chainIsoIff H g h sg sh _ (fun x=>p.mem_iff.mpr (H.full x)) f b)
#print axioms tallyCorrect
#print axioms substitutionCount
end A5.FiniteCheck
