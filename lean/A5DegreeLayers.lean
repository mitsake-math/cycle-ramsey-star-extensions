import A5ActualRank
namespace A5.Components
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem isolatedWalk {G:Graph V}{a b:V}(iso:∀x,¬G a x)(h:Walk G a b):a=b:=by
  induction h with|refl=>rfl|step _ e ih=>exact False.elim (iso _ (ih ▸ e))
theorem smallWide {G:Graph V}(sg:Simple G){q:Nat}(s:SmallSupport G q):Wide G q:=by
  obtain ⟨I,nd,len,iso⟩:=s;have c:=classCorrect sg
  exact ⟨classMap G sg,I,c.1,nd,fun x mx y _ eq=>isolatedWalk (iso x mx) ((c.2 _ _).mp eq),len⟩
theorem lowIffWide (H:Host V){G:Graph V}(sg:Simple G){n k:Nat}(_hk:3≤k)(_hn:2*k≤n)(size:H.all.length=n-1+(k-1)):
   graphRank G H.all≤k-1 ↔ Wide G (n-1):=by
  have bound:=classesLe sg H.all
  have eq:graphRank G H.all+classes G H.all=H.all.length:=Nat.sub_add_cancel bound
  rw [wideClass H sg];omega
def LowR(H:Host V)(G:Graph V)(k:Nat):Prop:=graphRank G H.all≤k-1
def BridgedR(H:Host V)(G:Graph V)(k:Nat):Prop:=graphRank G H.all=k ∧ HasBridge G
def InSlot(H:Host V)(G:Graph V)(k:Nat):Prop:=BridgedR H G k ∧ (TestA G k ∨ TestB G k)
theorem smallIsLow (H:Host V){G:Graph V}(sg:Simple G){n k:Nat}(hk:3≤k)(hn:2*k≤n)(size:H.all.length=n-1+(k-1))
    (small:SmallSupport G (n-1)):LowR H G k:=(lowIffWide H sg hk hn size).mpr (smallWide sg small)
theorem noLowJ (H:Host V){G:Graph V}{k:Nat}(pos:1≤k)(lo:LowR H G k)(br:BridgedR H G k):False:=by
  have a:graphRank G H.all≤k-1:=lo;have b:=br.1;omega
noncomputable def layerD(H:Host V)(G:Graph V)(n k:Nat):Nat:=by
  classical exact if SmallSupport G (n-1) then k+2 else if LowR H G k ∨ InSlot H G k then k+1 else k
theorem numericalDegree (H:Host V){G:Graph V}(sg:Simple G){n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (ord:H.all.length=CriticalSize n k)(range:¬(n%2=1 ∧ n<3*k))(except:¬(n%2=1 ∧ n=3*k ∧ Single G))(ok:Feasible G n k):
    Maximum G n (2*k) (layerD H G n k):=by
  classical
  unfold layerD
  have size:H.all.length=n-1+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  have main:=(HFS.mainUnconditional H sg hk hn ord).2 range
  have tier:=main.2.2 except (main.1.mp ok)
  by_cases small:SmallSupport G (n-1)
  · rw [if_pos small];exact tier.1 small
  rw [if_neg small]
  by_cases lo:LowR H G k
  · rw [if_pos (.inl lo)];exact (tier.2 small).1 ((lowIffWide H sg hk hn size).mp lo)
  have nw:¬Wide G (n-1):=fun g=>lo ((lowIffWide H sg hk hn size).mpr g)
  have br:BridgedR H G k:=((rankFeasibility H sg hk hn ord range).mp ok).resolve_left lo
  by_cases test:TestA G k ∨ TestB G k
  · rw [if_pos (.inr (show InSlot H G k from ⟨br,test⟩))];exact ((tier.2 small).2 nw).1 test
  · rw [if_neg (show ¬(LowR H G k ∨ InSlot H G k) from fun h=>h.elim lo (fun j=>test j.2))];exact ((tier.2 small).2 nw).2 test
#print axioms smallIsLow
#print axioms numericalDegree
end A5.Components
