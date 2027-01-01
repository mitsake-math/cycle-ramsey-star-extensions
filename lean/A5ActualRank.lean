import A5OddTopBin
namespace A5.Components
variable {V:Type} [DecidableEq V]
def reps(f:V→V):List V→List V
  | []=>[]
  | a::l=>if f a∈Fib.labels f l then reps f l else a::reps f l
theorem repMap(f:V→V)(u:List V):(reps f u).map f=Fib.labels f u:=by
  induction u with|nil=>rfl|cons a l ih=>by_cases a':f a∈Fib.labels f l <;> simp [reps,Fib.labels,a',ih]
theorem repSub(f:V→V)(u:List V):reps f u⊆u:=by
  induction u with
  | nil=>exact List.Subset.refl _
  | cons a l ih=>
    by_cases h:f a∈Fib.labels f l
    · rw [reps,if_pos h];intro x mx;exact List.mem_cons_of_mem a (ih mx)
    · rw [reps,if_neg h];exact List.cons_subset_cons _ ih
theorem repND(f:V→V)(u:List V):(reps f u).Nodup:=by
  have h:((reps f u).map f).Nodup:=by rw [repMap];exact Fib.labelsNodup .. 
  exact (List.pairwise_map.mp h).imp (fun ne eq=>ne (congrArg f eq))
theorem repSep(f:V→V)(u:List V):Sep f (reps f u):=by
  induction u with
  | nil=>intro x hx;contradiction
  | cons a l ih=>
    by_cases h:f a∈Fib.labels f l
    · rw [reps,if_pos h];exact ih
    · rw [reps,if_neg h];intro x hx y hy e
      rcases List.mem_cons.mp hx with ex|mx <;> rcases List.mem_cons.mp hy with ey|my
      · exact ex.trans ey.symm
      · subst x;exact False.elim (h ((Fib.labelsMem ..).mpr ⟨y,repSub f l my,e.symm⟩))
      · subst y;exact False.elim (h ((Fib.labelsMem ..).mpr ⟨x,repSub f l mx,e⟩))
      · exact ih x mx y my e
noncomputable def classMap (G:Graph V)(sg:Simple G):V→V:=Classical.choose (A5.labels sg)
theorem classCorrect {G:Graph V}(sg:Simple G):Invariant G (classMap G sg) ∧ ∀x y,classMap G sg x=classMap G sg y ↔ Walk G x y:=Classical.choose_spec (A5.labels sg)
noncomputable def classes(G:Graph V)(u:List V):Nat:=by classical exact if sg:Simple G then (Fib.labels (classMap G sg) u).length else 0
noncomputable def graphRank(G:Graph V)(u:List V):Nat:=u.length-classes G u
theorem classesLe {G:Graph V}(sg:Simple G)(u:List V):classes G u≤u.length:=by
  classical
  have h:=size_le (repND (classMap G sg) u) (repSub (classMap G sg) u)
  have sz:=congrArg List.length (repMap (classMap G sg) u);simp only [List.length_map] at sz
  simp only [classes,dif_pos sg];omega
theorem wideClass (H:Host V){G:Graph V}(sg:Simple G)(t:Nat):Wide G t ↔ t≤classes G H.all:=by
  classical
  let f:=classMap G sg
  have ctx:=classCorrect sg
  have eq:classes G H.all=(Fib.labels f H.all).length:=by simp [classes,sg,f]
  rw [eq];constructor
  · rintro ⟨g,L,inv,nd,sep,len⟩
    have be:((L.map f)).Nodup:=by
      apply List.pairwise_map.mpr;exact nd.imp_of_mem (fun ma mb ne same=>ne (sep _ ma _ mb (((ctx.2 _ _).mp same).same inv)))
    have sub:(L.map f)⊆Fib.labels f H.all:=by
      intro x mx;obtain ⟨a,_,rfl⟩:=List.mem_map.mp mx
      exact (Fib.labelsMem ..).mpr ⟨a,H.full a,rfl⟩
    have n:=size_le be sub;simpa only [List.length_map] using (Nat.le_trans (by simpa only [List.length_map] using len:t≤(L.map f).length) n)
  · intro cap
    have sz:=congrArg List.length (repMap f H.all);simp only [List.length_map] at sz
    exact ⟨f,reps f H.all,ctx.1,repND f H.all,repSep f H.all,by omega⟩
theorem actualRankTest (H:Host V){G:Graph V}(sg:Simple G){n k:Nat}(hk:3≤k)(hn:2*k≤n)(size:H.all.length=n-1+(k-1)):
    RankTest G (n-2) ↔ graphRank G H.all≤k-1 ∨ (graphRank G H.all=k ∧ HasBridge G):=by
  have bound:=classesLe sg H.all
  have eq:graphRank G H.all+classes G H.all=H.all.length:=Nat.sub_add_cancel bound
  have lower:(n-2)+1≤classes G H.all ↔ graphRank G H.all≤k-1:=by omega
  have high:n-2≤classes G H.all ∧ ¬(n-2)+1≤classes G H.all ↔ graphRank G H.all=k:=by omega
  simp only [RankTest,wideClass H sg,←and_assoc];rw [high,lower]
theorem rankFeasibility (H:Host V){G:Graph V}(sg:Simple G){n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (ord:H.all.length=CriticalSize n k)(range:¬(n%2=1 ∧ n<3*k)):
    Feasible G n k ↔ graphRank G H.all≤k-1 ∨ (graphRank G H.all=k ∧ HasBridge G):=by
  have size:H.all.length=n-1+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  exact ((HFS.mainUnconditional H sg hk hn ord).2 range).1.trans (actualRankTest H sg hk hn size)
#print axioms classCorrect
#print axioms wideClass
#print axioms actualRankTest
#print axioms rankFeasibility
end A5.Components
