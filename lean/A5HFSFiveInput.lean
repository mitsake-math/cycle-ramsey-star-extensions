import A5HFSReduction
import A5Milestone17
namespace A5.HFS
variable {V:Type} [DecidableEq V]
/-- Large-order part of the original HFS Lemma 5. No Hamiltonicity assumption on G itself. -/
def LemmaFiveInput (V:Type) [DecidableEq V]:=∀(G:Graph V)(U:List V),Simple G → U.Nodup →
  (∀x y,G x y → x∈U ∧ y∈U) → 15≤U.length → ¬BipartiteOn G →
  (U.length-1)*(U.length-1)+4<4*edgeCount G U → TwoOutside G U U.length → Nonempty (Cycle G (U.length-1))
theorem penultimateOfLemmaFive (h:LemmaFiveInput V):DensePenultimateInput V:=by
  classical
  intro G U sg nu big non dense ham
  obtain ⟨c⟩:=ham
  by_cases sm:U.length≤14
  · exact penultimateFourteenLocal sg nu big non dense c sm
  let D:=OnSet G U
  have sd:Simple D:=simpleOnSet sg U
  have p:c.s.Perm U:=permSameLength c.nd (fun x mx=>(c.edge _ mx).1) c.len
  have same:edgeCount D c.s=edgeCount G U:=by
    rw [edgesPerm D sd p]
    have sum:=sumCong U (f:=fun x=>degOn D x U) (g:=fun x=>degOn G x U) (fun _ m=>degreeInduced m)
    rw [handshake _ sd,handshake _ sg] at sum;omega
  have inequality:U.length*(U.length-2)≤(U.length-1)*(U.length-1):=by
    have e1:U.length=U.length-2+2:=by omega
    have e2:U.length-1=U.length-2+1:=by omega
    calc U.length*(U.length-2)=(U.length-2+2)*(U.length-2):=congrArg (·*(U.length-2)) e1
         _≤(U.length-2+1)*(U.length-2+1):=by simp [Nat.mul_add,Nat.add_mul];omega
         _=_:=by rw [←e2]
  apply Classical.byContradiction;intro ban
  have two:=hfsReduction sd c (by omega) ban (by rw [same];omega)
  apply ban
  have ans:=h D c.s sd c.nd (fun _ _ e=>⟨p.mem_iff.mpr e.1,p.mem_iff.mpr e.2.1⟩)
    (by rw [c.len];omega) non (by rwa [c.len,same]) (by rwa [c.len])
  simpa [c.len] using ans
theorem mainFromHFSFive (h:LemmaFiveInput V)(H:Host V){F:Graph V}(sf:Simple F){k n:Nat}(hk:3≤k)(hn:2*k≤n)(order:H.all.length=CriticalSize n k):
    ((n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ Single F) ∧ (Single F → Maximum F n (2*k) (2*k)))) ∧
    (¬ (n%2 = 1 ∧ n < 3*k) →
      ((Feasible F n k ↔ RankTest F (n-2)) ∧
       ((n%2 = 1 ∧ n = 3*k ∧ Single F) → Maximum F n (2*k) (2*k)) ∧
       (¬ (n%2 = 1 ∧ n = 3*k ∧ Single F) → RankTest F (n-2) → Tiers F n k))) :=
    mainFromPenultimate H sf hk hn order (penultimateOfLemmaFive h)
#print axioms penultimateOfLemmaFive
#print axioms mainFromHFSFive
end A5.HFS
