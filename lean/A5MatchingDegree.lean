import A5DominantSupport
namespace A5.Components
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem walkMatching{G:Graph V}(sg:Simple G)(mt:MatchingEdges G){x y:V}(w:Walk G x y):x=y ∨ G x y:=by
  induction w with
  | refl=>exact .inl rfl
  | step _ edge ih=>rcases ih with rfl|e;exact .inr edge;exact .inl (mt _ _ _ (sg.2 _ _ e) edge)
theorem connectedMatchingCap{G:Graph V}(sg:Simple G)(mt:MatchingEdges G){L:List V}(nd:L.Nodup)(co:ConnectedOn G L):L.length≤2:=by
  cases L with
  | nil=>simp
  | cons a l=>
    by_cases ex:∃y,G a y
    · obtain ⟨y,g⟩:=ex
      have sub:(a::l)⊆[a,y]:=by
        intro x mx;rcases walkMatching sg mt ((connectedIff sg _).mp co a x List.mem_cons_self mx) with h|h
        · simp [h]
        · have e:=mt a x y h g;simp [e]
      exact size_le nd sub
    · have sub:(a::l)⊆[a]:=by
        intro x mx;rcases walkMatching sg mt ((connectedIff sg _).mp co a x List.mem_cons_self mx) with h|h
        · simp [h]
        · exact False.elim (ex ⟨x,h⟩)
      have b:=size_le nd sub;simp only [List.length_cons,List.length_nil] at b ⊢;omega
omit [DecidableEq V] in
theorem dropMatching{G:Graph V}(m:MatchingEdges G)(a b:V):MatchingEdges (dropEdge G a b):=fun x y z h i=>m x y z h.1 i.1
theorem matchingNoSlots{G:Graph V}(sg:Simple G)(mt:MatchingEdges G){k:Nat}(hk:4≤k):¬(TestA G k ∨ TestB G k):=by
  rintro (⟨a,b,l,_,nd,len,_,co⟩|⟨z,t,d,e,l,nd,len,_,_,_,_,_,_,_,_,_,co⟩)
  · have cap:=connectedMatchingCap (simpleDrop sg a b) (dropMatching mt a b) nd co;omega
  · have cap:=connectedMatchingCap (simpleDrop (simpleDrop sg z t) d e) (dropMatching (dropMatching mt z t) d e) nd co;omega
theorem fullMatchingDegree(H:Host V){n k:Nat}(hk:4≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)){G:Graph V}(sg:Simple G)(ok:Feasible G n k)(eq:(supportKey H.all G).length=2*k):
    Maximum G n (2*k) k:=by
  classical
  have sz:H.all.length=n-1+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  obtain ⟨rank,mt⟩:=(feasibleSupport H (by omega) hn ord range sg ok).2 eq
  have nsmall:¬SmallSupport G (n-1):=by rw [smallByKey H];omega
  have nlow:¬LowR H G k:=by unfold LowR;omega
  have nslot:¬InSlot H G k:=fun h=>matchingNoSlots sg mt hk h.2
  have ex:¬(n%2=1 ∧ n=3*k ∧ Single G):=by
    rintro ⟨_,_,one⟩;have cap:=singleSupport H one;omega
  have d:=numericalDegree H sg (by omega) hn ord range ex ok
  simpa [layerD,nsmall,nlow,nslot] using d
#print axioms matchingNoSlots
#print axioms fullMatchingDegree
end A5.Components
