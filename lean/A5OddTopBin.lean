import A5HighBins
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
theorem singleSupport(H:Host V){G:Graph V}(s:Single G):(supportKey H.all G).length≤2:=by
  classical obtain ⟨a,b,all⟩:=s
  have sub:supportKey H.all G⊆[a,b]:=by
    intro x hx;obtain ⟨_,⟨y,g⟩⟩:=(show x∈supportKey H.all G ↔ x∈H.all ∧ Active G x by simp [supportKey]).mp hx
    rcases all x y g with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  exact size_le (H.nd.filter _) sub
theorem equalityTopIff(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (odd:n%2=1)(eq:n=3*k)(G:Graph V)(sg:Simple G):
    SmallSupport G (n-1) ∧ ¬Single G ↔ Feasible G n k ∧ Maximum G n (2*k) (k+2):=by
  have size:H.all.length=(n-1)+(k-1):=by rw [CriticalSize,if_pos odd] at ord;omega
  obtain ⟨x,_⟩:=List.exists_mem_of_length_pos (show 0<H.all.length by omega)
  have main:=(HFS.mainUnconditional H sg hk hn ord).2 (by omega)
  constructor
  · rintro ⟨small,notSingle⟩
    have ok:Feasible G n k:=(feasibleIffStar x).mpr ⟨k+2,topStar H sg hk hn size small⟩
    exact ⟨ok,(main.2.2 (fun h=>notSingle h.2.2) (main.1.mp ok)).1 small⟩
  · rintro ⟨ok,max⟩
    have notSingle:¬Single G:=by
      intro single;have bad:=SingleCount.maxUnique max (main.2.1 ⟨odd,eq,single⟩);omega
    refine ⟨?_,notSingle⟩;apply Classical.byContradiction;intro ns
    have t:=(main.2.2 (fun h=>notSingle h.2.2) (main.1.mp ok)).2 ns
    by_cases wide:Wide G (n-1)
    · have bad:=SingleCount.maxUnique max (t.1 wide);omega
    · by_cases test:TestA G k ∨ TestB G k
      · have bad:=SingleCount.maxUnique max ((t.2 wide).1 test);omega
      · have bad:=SingleCount.maxUnique max ((t.2 wide).2 test);omega
theorem equalityTopFamily(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (odd:n%2=1)(eq:n=3*k):
    ∃ L: List (Graph V),L.Nodup ∧ L.length=topNumber H.all.length (k-1)-(1+pairsN H.all.length) ∧
    ∀G,G∈L ↔ Simple G ∧ Feasible G n k ∧ Maximum G n (2*k) (k+2):=by
  classical
  have sz:H.all.length=(n-1)+(k-1):=by rw [CriticalSize,if_pos odd] at ord;omega
  have pos:0<H.all.length:=by omega
  let A:=atMostSupport H.all (k-1)
  let p:=fun G:Graph V=>decide (Single G)
  have memA(G:Graph V):G∈A ↔ Simple G ∧ (supportKey H.all G).length≤k-1:=by
    rw [show A=atMostSupport H.all (k-1) from rfl,supportLimitIff H.nd,allGraphsIff]
    constructor
    · exact fun ⟨⟨sg,_⟩,sup⟩=>⟨sg,sup⟩
    · exact fun ⟨sg,sup⟩=>⟨⟨sg,fun x y _=>⟨H.full x,H.full y⟩⟩,sup⟩
  have nd:A.Nodup:=(supportLimitCount H.nd (k-1)).1
  have f(G:Graph V):G∈A.filter p ↔ G∈SingleCount.graphs H.all:=by
    rw [SingleCount.enumerates H pos G,List.mem_filter,memA];simp only [p,decide_eq_true_eq]
    constructor
    · exact fun ⟨⟨sg,_⟩,s⟩=>⟨sg,s⟩
    · intro ⟨sg,s⟩;have h:=singleSupport H s;exact ⟨⟨sg,by omega⟩,s⟩
  have card:(A.filter p).length=(SingleCount.graphs H.all).length:=
    Nat.le_antisymm (size_le (nd.filter _) (fun x h=>(f x).mp h))
       (size_le (SingleCount.graphsND H.nd) (fun x h=>(f x).mpr h))
  rw [SingleCount.graphCount] at card;have cut:=cutLength A p
  have sc:A.length=topNumber H.all.length (k-1):=(supportLimitCount H.nd (k-1)).2
  refine ⟨A.filter (fun G=> !(p G)),nd.filter _,by omega,?_⟩
  intro G
  have bu:(supportKey H.all G).length≤k-1 ↔ SmallSupport G (n-1):=by rw [smallByKey H];omega
  rw [List.mem_filter,memA,bu];simp only [p,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · exact fun ⟨⟨sg,s⟩,ns⟩=>⟨sg,(equalityTopIff H hk hn ord odd eq G sg).mp ⟨s,ns⟩⟩
  · rintro ⟨sg,a,b⟩;obtain ⟨s,ns⟩:=(equalityTopIff H hk hn ord odd eq G sg).mpr ⟨a,b⟩;exact ⟨⟨sg,s⟩,ns⟩
#print axioms equalityTopIff
#print axioms equalityTopFamily
end A5.Components
