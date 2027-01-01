import A5BipDeletion
import A5FullCircumference
namespace A5
set_option grind.warning false
variable {V :Type} [DecidableEq V]

/-- Precise Hamiltonian pancyclicity statement of Häggkvist--Faudree--Schelp,
on a vertex list of order at least three. This is still a hypothesis. -/
def HFSPancyclicInput (V:Type) := ∀(G:Graph V) (U:List V),Simple G → U.Nodup →
    ¬BipartiteOn (OnSet G U) → (U.length-1)*(U.length-1)+4<4*edgeCount G U →
    Nonempty (Cycle (OnSet G U) U.length) →
    ∀d,3≤d → d≤U.length → Nonempty (Cycle (OnSet G U) d)

theorem survivesLowDegree {k d e:Nat} (low:2*d<k+2) (old:(k+1)*(k+1)+4<4*(e+d)) :
    k*k+4<4*e :=by
  let t:=k/2
  have par:k=2*t ∨ k=2*t+1:=by dsimp [t];omega
  rcases par with h|h <;> rw [h] at old low ⊢ <;>
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm t 2] at old ⊢ <;> omega

theorem denseAfterLowDeletion {G:Graph V} (sg:Simple G) {U:List V} {u:V}
    (mu:u∈U) (big:2≤U.length) (low:2*degOn G u U<U.length)
    (old:(U.length-1)*(U.length-1)+4<4*edgeCount G U) :
    ((U.erase u).length-1)*((U.erase u).length-1)+4<4*edgeCount G (U.erase u) :=by
  have p:=List.perm_cons_erase mu
  have d:=degPerm G u p
  rw [degCons] at d
  have no : flagEdge G u u=false :=by simpa [flagEdge] using sg.1 u
  rw [no] at d;simp at d
  have e:=edgesPerm G sg p
  change edgeCount G U=degOn G u (U.erase u)+edgeCount G (U.erase u) at e
  rw [e,Nat.add_comm (degOn G u (U.erase u))] at old
  rw [d] at low
  have l:=List.length_erase_of_mem mu
  let k:=(U.erase u).length-1
  have z:U.length=k+2:=by dsimp [k];omega
  have v:U.length-1=k+1:=by omega
  exact survivesLowDegree (k:=k) (d:=degOn G u (U.erase u)) (by omega) (by rwa [←v])

theorem brandtFromHamiltonian (hfs:HFSPancyclicInput V) : BrandtInput V :=by
  intro G U sg nu _ non dense L d original hd hdL
  have aux (S:List V) (nS:S.Nodup) (notBi:¬BipartiteOn (OnSet G S))
      (many:(S.length-1)*(S.length-1)+4<4*edgeCount G S) (L:Nat) (hdL:d≤L) (orig:Nonempty (Cycle (OnSet G S) L)) :
      Nonempty (Cycle (OnSet G S) d) :=by
    generalize hn:S.length=n
    induction n using Nat.strongRecOn generalizing S L with
    | ind n ih =>
      have bound (j:Nat) (cy:Nonempty (Cycle (OnSet G S) j)) : j≤S.length:=by
        obtain ⟨c⟩:=cy;rw [←c.len];exact size_le c.nd (fun t m=>(c.edge t m).1)
      obtain ⟨l,le,cy,mx⟩:=maxNatWitness (P:=fun j=>Nonempty (Cycle (OnSet G S) j)) ⟨L,bound L orig,orig⟩
      have ll:=mx L (bound L orig) orig
      have maxAt:MaxCycleAt (OnSet G S) l:=fun j h w=>Nat.not_le_of_gt h (mx j (bound j w) w)
      by_cases e:l=S.length
      · exact hfs G S sg nS notBi many (e ▸ cy) d hd (by omega)
      obtain ⟨c⟩:=cy
      obtain ⟨u,mu,out,low⟩:=brandtLowOutside sg nS c (by omega) (by omega) maxAt
      have den:=denseAfterLowDeletion sg mu (by omega) low many
      let W:=S.erase u
      have ins (t:V) (m:t∈c.s):t∈W:=nS.mem_erase_iff.mpr ⟨fun h=>out (h ▸ m),(c.edge t m).1⟩
      let small:Cycle (OnSet G W) l:=⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,
        fun t m=>⟨ins t m,ins _ (c.inside t m),(c.edge t m).2.2⟩,c.cut⟩
      have nb:=bipDeletionImpossible sg nS mu small maxAt notBi den
      have sl:=List.length_erase_of_mem mu
      have sub (j:Nat) (w:Nonempty (Cycle (OnSet G W) j)) : Nonempty (Cycle (OnSet G S) j):=by
        obtain ⟨c⟩:=w;exact weakenCycle c (fun _ _ e=>⟨List.mem_of_mem_erase e.1,List.mem_of_mem_erase e.2.1,e.2.2⟩)
      have w:=ih W.length (by dsimp [W];omega) W (nS.erase u) nb den
      exact sub d (w l (by omega) ⟨small⟩ rfl)
  exact aux U nu non dense L hdL original

theorem mainFromHamiltonian (H : Host V) {F : Graph V} (sf : Simple F) {k n : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (order : H.all.length = CriticalSize n k)
    (hfs : HFSPancyclicInput V) :
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
  mainFromBrandt H sf hk hn order (brandtFromHamiltonian hfs)
#print axioms brandtFromHamiltonian
#print axioms mainFromHamiltonian
end A5


