import A5Bipartite
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V]
/-- At most D forbidden interior fillers for each gap suffice when the
interior clique-sized reservoir has at least k+D distinct points. -/
theorem cycleFromGaps {G : Graph V} {u X : List V} {k D : Nat} (hk : 2≤k)
    (gap : Gaps G u X D) (nu : u.Nodup) (nx : X.Nodup) (dis : ∀ a, a∈X → a∉u)
    (room : k+D≤u.length) (large : k≤X.length) : Nonempty (Cycle G (2*k)) := by
  let l := X.take k
  have nl : l.Nodup := nx.sublist (List.take_sublist ..)
  have sl : l ⊆ X := (List.take_sublist ..).subset
  have ll : l.length=k := by simp [l,Nat.min_eq_left large]
  match l,nl,sl,ll with
  | a::b::xs,nd,sm,eq =>
    simp only [List.length_cons] at eq
    have ba : (b::a::xs).Nodup := by simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢; grind
    have sb : (b::a::xs)⊆X := by intro i mi; apply sm; simp only [List.mem_cons] at mi ⊢; grind
    have ma := sm (show a∈a::b::xs by simp)
    have mb := sm (show b∈a::b::xs by simp)
    have ab : a≠b := by intro h; subst b; simp at nd
    obtain ⟨bad,ld,good⟩ := gap a b ma mb ab
    obtain ⟨i,mi,ni⟩ := fresh (bans := bad) nu (by omega)
    obtain ⟨ai,ib⟩ := good i mi ni
    obtain ⟨w,hw,nw,lw,sw⟩ := weave gap nu dis ba sb [i] (by simp; omega)
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have outb := dis b mb; have outa := dis a ma
    have old (t : V) (o : t∉u) (ns : t∉xs) : t∉w := fun m => (sw t m).elim ns (fun h => o h.1)
    have aw := old a outa nd.1.2; have bw := old b outb nd.2.1
    have iw : i∉w := by
      intro m; rcases sw i m with h|h
      · exact dis i (sm (by simp [h])) mi
      exact h.2 (by simp)
    have full : (a::i::b::w).Nodup := by simp only [List.nodup_cons,List.mem_cons,not_or]; grind
    exact closeChain full (by simp; omega) (by omega) ⟨ai,ib,hw⟩
  | [],_,_,e => simp at e; omega
  | [_],_,_,e => simp at e; omega

theorem completeCrossCycle {G : Graph V} (sg : Simple G) {u X : List V} {k : Nat}
    (hk : 2≤k) (nu : u.Nodup) (nx : X.Nodup) (dis : ∀ a, a∈X → a∉u)
    (room : k≤u.length) (large : k≤X.length) (edge : ∀ a i, a∈X → i∈u → G a i) :
    Nonempty (Cycle G (2*k)) := by
  apply cycleFromGaps (D := 0) hk _ nu nx dis (by omega) large
  intro x y mx my _
  exact ⟨[],by simp,fun i mi _ => ⟨edge x i mx mi,sg.2 _ _ (edge y i my mi)⟩⟩
#print axioms cycleFromGaps
#print axioms completeCrossCycle
end A5
