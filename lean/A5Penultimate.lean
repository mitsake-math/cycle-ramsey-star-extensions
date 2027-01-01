import A5PenultimateBip
namespace A5
variable {V:Type} [DecidableEq V]

/-- Only the penultimate circumference is requested; no cycle length below N−1
is included in the remaining external hypothesis. -/
def DensePenultimateInput (V:Type) := ∀(G:Graph V) (U:List V),Simple G → U.Nodup → 4≤U.length →
    ¬BipartiteOn (OnSet G U) → (U.length-1)*(U.length-1)+4<4*edgeCount G U →
    Nonempty (Cycle (OnSet G U) U.length) → Nonempty (Cycle (OnSet G U) (U.length-1))

theorem hfsFromPenultimate (pen:DensePenultimateInput V) : HFSPancyclicInput V :=by
  intro G U sg nu non dense ham d lo hi
  generalize hn:U.length=n
  induction n using Nat.strongRecOn generalizing U with
  | ind n ih =>
    by_cases top:d=U.length
    · exact top ▸ ham
    have big:4≤U.length:=by omega
    obtain ⟨c⟩:=pen G U sg nu big non dense ham
    obtain ⟨u,mu,out⟩:=fresh (bans:=c.s) nu (by rw [c.len];omega)
    let W:=U.erase u
    have len:W.length=U.length-1:=List.length_erase_of_mem mu
    have ins (t:V) (m:t∈c.s):t∈W:=nu.mem_erase_iff.mpr ⟨fun h=>out (h ▸ m),(c.edge t m).1⟩
    have p:=permSameLength c.nd (fun i m=>ins i m) (c.len.trans len.symm)
    have dU:=degPerm G u (List.perm_cons_erase mu)
    rw [degCons] at dU
    have no:flagEdge G u u=false:=by simpa [flagEdge] using sg.1 u
    rw [no] at dU;simp at dU
    by_cases low:2*degOn G u U<U.length
    · have den:=denseAfterLowDeletion sg mu (by omega) low dense
      let small:Cycle (OnSet G W) (U.length-1):=⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,
          fun t m=>⟨ins t m,ins _ (c.inside t m),(c.edge t m).2.2⟩,c.cut⟩
      have cw:Cycle (OnSet G W) W.length:=len ▸ small
      by_cases bip:BipartiteOn (OnSet G W)
      · exact pancyclicBipDeletion sg nu mu non dense den bip cw lo hi
      · obtain ⟨q⟩:=ih W.length (by omega) W (nu.erase u) bip den ⟨cw⟩ (by omega) rfl
        exact weakenCycle q (fun _ _ e=>⟨List.mem_of_mem_erase e.1,List.mem_of_mem_erase e.2.1,e.2.2⟩)
    · have same:degOn (OnSet G U) u c.s=degOn G u c.s:=by
        apply congrArg List.length;apply List.filter_congr
        intro t mt;simp [flagEdge,OnSet,mu,(c.edge t mt).1]
      have dw:degOn G u c.s=degOn G u W:=degPerm G u p
      change degOn G u U=degOn G u W at dU
      exact heavyOutsidePancyclic (simpleOnSet sg U) c out (by rw [same,dw];omega) lo (by omega)

theorem mainFromPenultimate (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (pen : DensePenultimateInput V) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  mainFromHamiltonian H sf hk hn order (hfsFromPenultimate pen)
#print axioms hfsFromPenultimate
#print axioms mainFromPenultimate
end A5


