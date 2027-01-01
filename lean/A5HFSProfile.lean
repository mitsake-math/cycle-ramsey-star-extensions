import A5CompactTight
namespace A5.HFS
variable {V:Type}
def profile (n a b c:Nat):Prop:=
  (n-1≤b ∧ n-3≤a ∧ n-3≤c) ∨ (n≤b ∧ (n-3≤a ∨ n-3≤c))
private def low (n v:Nat):Nat:=if v≤n-4 then 1 else 0
private theorem charge {n a b c:Nat}(big:4≤n)(cap:b≤n)(no:¬profile n a b c):
    b+low n b+low n b≤n-2+low n a+low n c:=by
  unfold profile at no;unfold low;split <;> split <;> split <;> omega
theorem degreeProfile {G:Graph V}{n:Nat}(c:Cycle G n)(big:4≤n)(s:V→Nat)
    (cap:∀v,v∈c.s → s v≤n)(large:n*(n-2)<sumOn c.s s):
    ∃x,x∈c.s ∧ profile n (s x) (s (c.next (c.next x))) (s (c.next (c.next (c.next (c.next x))))):=by
  classical
  apply Classical.byContradiction;intro no
  let f:=fun v=>low n (s v)
  let j:=fun v=>c.next (c.next v)
  have hh(x:V)(m:x∈c.s):s (j x)+f (j x)+f (j x)≤n-2+f x+f (j (j x)):=by
    apply charge big (cap _ (c.inside _ (c.inside _ m)));exact fun h=>no ⟨x,m,h⟩
  have bound:sumOn c.s (fun x=>s (j x)+f (j x)+f (j x))≤sumOn c.s (fun x=>n-2+f x+f (j (j x))):=by
    let L:=c.s;show sumOn L _≤sumOn L _
    have hgen (l:List V)(sub:l⊆c.s):sumOn l (fun x=>s (j x)+f (j x)+f (j x))≤sumOn l (fun x=>n-2+f x+f (j (j x))):=by
      induction l with
      | nil=>exact Nat.le_refl _
      | cons a l ih=>exact Nat.add_le_add (hh _ (sub (List.mem_cons_self ..))) (ih (fun t m=>sub (List.mem_cons_of_mem _ m)))
    exact hgen _ (fun _ x=>x)
  have shift (g:V→Nat):sumOn c.s (fun v=>g (j v))=sumOn c.s g:=
    (cycSumNext c (fun v=>g (c.next v))).trans (cycSumNext c g)
  have shift4:sumOn c.s (fun v=>f (j (j v)))=sumOn c.s f:=(shift (fun v=>f (j v))).trans (shift f)
  simp only [sumAdd] at bound
  rw [shift s,shift f,shift4] at bound
  have base:=sumConstantLe c.s (fun _=>n-2) (n-2) (fun _ _=>Nat.le_refl _);rw [c.len] at base;omega
noncomputable def rimSum {G:Graph V}{n:Nat}(c:Cycle G n)(a:V):Nat:=degOn G a c.s+degOn G (c.next a) c.s
theorem hfsLemmaFour {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(big:6≤n)
    (dense:n*(n-2)<4*edgeCount G c.s)(cap:∀a,a∈c.s → rimSum c a≤n):
    ∃x,x∈c.s ∧ profile n (rimSum c x) (rimSum c (c.next (c.next x)))
                             (rimSum c (c.next (c.next (c.next (c.next x))))):=by
  apply degreeProfile c (by omega) _ cap
  unfold rimSum;rw [sumAdd,cycSumNext c (fun a=>degOn G a c.s),handshake _ sg];omega
#print axioms degreeProfile
#print axioms hfsLemmaFour
end A5.HFS
