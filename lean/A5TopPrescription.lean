import A5ActiveCounts
import A5SingleSpectrum
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
theorem smallByKey (H:Host V)(G:Graph V)(q:Nat):
    SmallSupport G q ↔ (supportKey H.all G).length+q≤H.all.length:=by
  classical
  let p:=fun x=>decide (Active G x)
  let I:=H.all.filter fun x=> !(p x)
  have mem(x:V):x∈I ↔ ∀y,¬G x y:=by simp [I,p,Active,H.full]
  have cuts:(supportKey H.all G).length+I.length=H.all.length:=cutLength _ p
  constructor
  · rintro ⟨l,nd,len,isol⟩;have sub:l⊆I:=fun x mx=>(mem x).mpr (isol x mx)
    have q:=size_le nd sub;omega
  · intro h;exact ⟨I,H.nd.filter _,by omega,fun x mx=>(mem x).mp mx⟩
def topNumber(N m:Nat):Nat:=((List.range (m+1)).map (fun i=>binom N i*ordinaryQ i)).sum
theorem topNonexceptionalRange (H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n≤3*k))(G:Graph V)(sg:Simple G):
    SmallSupport G (n-1) ↔ Feasible G n k ∧ Maximum G n (2*k) (k+2):=by
  have sz:H.all.length=(n-1)+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  have pos:0<H.all.length:=by omega
  obtain ⟨x,_⟩:=List.exists_mem_of_length_pos pos
  have main:=(HFS.mainUnconditional H sg hk hn ord).2 (by intro ⟨o,l⟩;exact range ⟨o,Nat.le_of_lt l⟩)
  have no:¬(n%2=1 ∧ n=3*k ∧ Single G):=fun ⟨o,e,_⟩=>range ⟨o,Nat.le_of_eq e⟩
  constructor
  · intro small
    have ok:Feasible G n k:=(feasibleIffStar x).mpr ⟨k+2,topStar H sg hk hn sz small⟩
    exact ⟨ok,(main.2.2 no (main.1.mp ok)).1 small⟩
  · rintro ⟨ok,max⟩
    apply Classical.byContradiction;intro ns
    have t:=(main.2.2 no (main.1.mp ok)).2 ns
    by_cases wide:Wide G (n-1)
    · have bad:=SingleCount.maxUnique max (t.1 wide);omega
    · by_cases test:TestA G k ∨ TestB G k
      · have bad:=SingleCount.maxUnique max ((t.2 wide).1 test);omega
      · have bad:=SingleCount.maxUnique max ((t.2 wide).2 test);omega
theorem prescriptionTopBin(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n≤3*k)):
    let L:=atMostSupport H.all (k-1)
    L.Nodup ∧ L.length=topNumber H.all.length (k-1) ∧
    ∀G,G∈L ↔ Simple G ∧ Feasible G n k ∧ Maximum G n (2*k) (k+2):=by
  have sz:H.all.length=(n-1)+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  obtain ⟨nd,len⟩:=supportLimitCount H.nd (k-1)
  refine ⟨nd,len,?_⟩
  intro G
  rw [supportLimitIff H.nd,allGraphsIff]
  have bu:(supportKey H.all G).length≤k-1 ↔ SmallSupport G (n-1):=by rw [smallByKey H];omega
  rw [bu];constructor
  · rintro ⟨⟨sg,_⟩,ss⟩;exact ⟨sg,(topNonexceptionalRange H hk hn ord range G sg).mp ss⟩
  · rintro ⟨sg,ok,max⟩;exact ⟨⟨sg,fun x y _=>⟨H.full x,H.full y⟩⟩,(topNonexceptionalRange H hk hn ord range G sg).mpr ⟨ok,max⟩⟩
#print axioms smallByKey
#print axioms topNonexceptionalRange
#print axioms prescriptionTopBin
end A5.Components
