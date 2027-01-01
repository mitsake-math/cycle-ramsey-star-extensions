import A5ExactThirdChart
import A5ThirdBounds
namespace A5
open FiniteCheck
set_option maxHeartbeats 1000000
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {R B F:Graph V}
def thirdMap(t:PaperThird R B):Fin 7→V:=entry [t.x,t.y,t.d,t.e,t.a,t.b,t.c] (by simp)
theorem thirdInject(t:PaperThird R B)(i j:Fin 7)(eq:thirdMap t i=thirdMap t j):i=j:=entryInj t.nd (by simp) i j eq
theorem thirdOnto(t:PaperThird R B)(x:V):∃i:Fin 7,thirdMap t i=x:=by
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem (t.full x)
  exact ⟨⟨i,by simpa using hi⟩,eq⟩
theorem namedSeven(i:Fin 7):i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6:=by
  have v:∀i:Fin 7,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6:=by decide
  exact v i
theorem redOutsideAt(t:PaperThird R B){z i:Fin 7}(hz:z.val<2)(hi:2≤i.val)
    (e:R (thirdMap t z) (thirdMap t i)): (z=0 ∧ i=2) ∨ (z=1 ∧ i=3):=by
  have zm:thirdMap t z∈[t.x,t.y]:=by rcases namedSeven z with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact List.Mem.head _ | exact List.Mem.tail _ (.head _) | contradiction | omega
  have im:thirdMap t i∈[t.d,t.e,t.a,t.b,t.c]:=by
    rcases namedSeven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · omega
    · change t.d∈[t.d,t.e,t.a,t.b,t.c];simp
    · change t.e∈[t.d,t.e,t.a,t.b,t.c];simp
    · change t.a∈[t.d,t.e,t.a,t.b,t.c];simp
    · change t.b∈[t.d,t.e,t.a,t.b,t.c];simp
    · change t.c∈[t.d,t.e,t.a,t.b,t.c];simp
  rcases t.redCross _ zm _ im e with ⟨h,q⟩|⟨h,q⟩
  · exact .inl ⟨thirdInject t _ 0 h,thirdInject t _ 2 q⟩
  · exact .inr ⟨thirdInject t _ 1 h,thirdInject t _ 3 q⟩
theorem thirdBlueMaxBound(t:PaperThird R B)(sg:Simple B)(i j:Fin 7)(edge:B (thirdMap t i) (thirdMap t j)):rel thirdBlueMax i j:=by
  have nd:=t.nd
  have noD:t.d∉[t.a,t.b,t.c]:=by simp [List.nodup_cons] at nd ⊢;grind
  have noE:t.e∉[t.a,t.b,t.c]:=by simp [List.nodup_cons] at nd ⊢;grind
  rcases namedSeven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases namedSeven j with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · exact False.elim (((t.blueMissing t.x (by simp) t.d (by simp)).mpr (.inl ⟨rfl,rfl⟩)) edge)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · exact False.elim (((t.blueMissing t.y (by simp) t.e (by simp)).mpr (.inr ⟨rfl,rfl⟩)) edge)
  · rfl
  · rfl
  · rfl
  · exact False.elim (((t.blueMissing t.x (by simp) t.d (by simp)).mpr (.inl ⟨rfl,rfl⟩)) (sg.2 _ _ edge))
  · rfl
  · exact False.elim (sg.1 _ edge)
  · exact False.elim (noD ((t.inside t.d t.e (by simp) (by simp) edge).1))
  · exact False.elim (noD ((t.inside t.d t.a (by simp) (by simp) edge).1))
  · exact False.elim (noD ((t.inside t.d t.b (by simp) (by simp) edge).1))
  · exact False.elim (noD ((t.inside t.d t.c (by simp) (by simp) edge).1))
  · rfl
  · exact False.elim (((t.blueMissing t.y (by simp) t.e (by simp)).mpr (.inr ⟨rfl,rfl⟩)) (sg.2 _ _ edge))
  · exact False.elim (noD ((t.inside t.d t.e (by simp) (by simp) (sg.2 _ _ edge)).1))
  · exact False.elim (sg.1 _ edge)
  · exact False.elim (noE ((t.inside t.e t.a (by simp) (by simp) edge).1))
  · exact False.elim (noE ((t.inside t.e t.b (by simp) (by simp) edge).1))
  · exact False.elim (noE ((t.inside t.e t.c (by simp) (by simp) edge).1))
  · rfl
  · rfl
  · exact False.elim (noD ((t.inside t.d t.a (by simp) (by simp) (sg.2 _ _ edge)).1))
  · exact False.elim (noE ((t.inside t.e t.a (by simp) (by simp) (sg.2 _ _ edge)).1))
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (noD ((t.inside t.d t.b (by simp) (by simp) (sg.2 _ _ edge)).1))
  · exact False.elim (noE ((t.inside t.e t.b (by simp) (by simp) (sg.2 _ _ edge)).1))
  · rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · rfl
  · exact False.elim (noD ((t.inside t.d t.c (by simp) (by simp) (sg.2 _ _ edge)).1))
  · exact False.elim (noE ((t.inside t.e t.c (by simp) (by simp) (sg.2 _ _ edge)).1))
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
theorem thirdRedNoXYBound(t:PaperThird R B)(sg:Simple R)(xy:¬R t.x t.y)(i j:Fin 7)(edge:R (thirdMap t i) (thirdMap t j)):rel thirdRedNoXY i j:=by
  rcases namedSeven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases namedSeven j with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (sg.1 _ edge)
  · exact False.elim (xy edge)
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (3:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (3:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=3) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=4) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=5) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=6) (by decide) (by decide) edge))
  · exact False.elim (xy (sg.2 _ _ edge))
  · exact False.elim (sg.1 _ edge)
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (2:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (2:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=2) (by decide) (by decide) edge))
  · rfl
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=4) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=5) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=6) (by decide) (by decide) edge))
  · rfl
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (2:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (2:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=2) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (3:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (3:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=3) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=4) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=4) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=5) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=5) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=6) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=6) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
theorem thirdRedWithXYBound(t:PaperThird R B)(sg:Simple R)(xy:R t.x t.y)(i j:Fin 7)(edge:R (thirdMap t i) (thirdMap t j)):rel thirdRedWithXY i j:=by
  rcases namedSeven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases namedSeven j with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (3:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (3:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=3) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=4) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=5) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=6) (by decide) (by decide) edge))
  · rfl
  · exact False.elim (sg.1 _ edge)
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (2:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (2:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=2) (by decide) (by decide) edge))
  · rfl
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=4) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=5) (by decide) (by decide) edge))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=6) (by decide) (by decide) edge))
  · rfl
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (2:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (2:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=2) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (3:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (3:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=3) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
  · rfl
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=4) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (4:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (4:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=4) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · exact False.elim (sg.1 _ edge)
  · exact False.elim (t.exclude xy t.a t.b (by simp) (by simp) edge)
  · exact False.elim (t.exclude xy t.a t.c (by simp) (by simp) edge)
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=5) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (5:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (5:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=5) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · exact False.elim (t.exclude xy t.a t.b (by simp) (by simp) (sg.2 _ _ edge))
  · exact False.elim (sg.1 _ edge)
  · exact False.elim (t.exclude xy t.b t.c (by simp) (by simp) edge)
  · exact False.elim ((by decide : ¬(((0:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((0:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=0) (i:=6) (by decide) (by decide) (sg.2 _ _ edge)))
  · exact False.elim ((by decide : ¬(((1:Fin 7)=0 ∧ (6:Fin 7)=2) ∨ ((1:Fin 7)=1 ∧ (6:Fin 7)=3))) (redOutsideAt t (z:=1) (i:=6) (by decide) (by decide) (sg.2 _ _ edge)))
  · rfl
  · rfl
  · exact False.elim (t.exclude xy t.a t.c (by simp) (by simp) (sg.2 _ _ edge))
  · exact False.elim (t.exclude xy t.b t.c (by simp) (by simp) (sg.2 _ _ edge))
  · exact False.elim (sg.1 _ edge)

theorem thirdPull(t:PaperThird R B){G:Graph V}{D:BGraph (Fin 7)}
    (pr:∀i j,G (thirdMap t i) (thirdMap t j)→rel D i j)(no:¬Nonempty (Cycle (rel D) 6)):
    ¬Nonempty (Cycle G 6):=by
  classical
  let f(x:V):Fin 7:=Classical.choose (thirdOnto t x)
  have rep(x:V):thirdMap t (f x)=x:=Classical.choose_spec (thirdOnto t x)
  exact cyclePull f (fun x y e=>(rep x).symm.trans ((congrArg (thirdMap t) e).trans (rep y)))
    (fun x y g=>pr (f x) (f y) (by rwa [rep,rep])) (by decide) no
theorem paperThirdSafe(o:Old F R B)(t:PaperThird R B):Safe F R B 6 6:=by
  refine ⟨o.1,o.2.1,o.2.2.1,o.2.2.2,?_,thirdPull t (thirdBlueMaxBound t o.2.1) thirdBlueMaxFree⟩
  by_cases xy:R t.x t.y
  · exact thirdPull t (thirdRedWithXYBound t o.1 xy) thirdRedWithXYFree
  · exact thirdPull t (thirdRedNoXYBound t o.1 xy) thirdRedNoXYFree
theorem exactSixStructure(H:Host V)(order:H.all.length=7)(o:Old F R B):
    Safe F R B 6 6 ↔ (Nonempty (Large R B 6 3) ∨ Nonempty (PaperThird R B)) ∨
      (Nonempty (Large B R 6 3) ∨ Nonempty (PaperThird B R)):=by
  have rev:Old F B R:=⟨o.2.1,o.1,fun x y ne=>(o.2.2.1 x y ne).symm,fun x y=>(o.2.2.2 x y).trans and_comm⟩
  constructor
  · intro safe;rcases sevenRawPartition H order F R B safe with ⟨r⟩|⟨r⟩
    · exact .inl (r.elim (fun z=>exactSixFromRaw z safe))
    · exact .inr (r.elim (fun z=>exactSixFromRaw z (swapSafe safe)))
  · rintro ((⟨l⟩|⟨t⟩)|(⟨l⟩|⟨t⟩))
    · exact l.elim (fun z=>largeSafe o (by decide) (by decide) z)
    · exact t.elim (paperThirdSafe o)
    · exact l.elim (fun z=>swapSafe (largeSafe rev (by decide) (by decide) z))
    · exact t.elim (fun z=>swapSafe (paperThirdSafe rev z))
#print axioms paperThirdSafe
#print axioms exactSixStructure
end A5
