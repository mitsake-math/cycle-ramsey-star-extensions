import A5MatchingRankExact
import A5OddBelowTotals
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
def paired:List V→Graph V
  | []=>fun _ _=>False
  | [_]=>fun _ _=>False
  | a::b::l=>fun x y=>Pair a b x y ∨ paired l x y
omit [DecidableEq V] in
theorem pairedOn (r:Nat)(u:List V)(nd:u.Nodup)(le:u.length=2*r):
    Simple (paired u) ∧ Supported (paired u) u ∧ MatchingEdges (paired u) ∧ NoIsolates (paired u) u:=by
  induction r generalizing u with
  | zero=>
    have e:u=[]:=List.length_eq_zero_iff.mp (by omega);subst u
    exact ⟨⟨fun _ h=>h,fun _ _ h=>h.elim⟩,fun _ _ h=>h.elim,fun _ _ _ h=>h.elim,fun _ h=>False.elim (List.not_mem_nil h)⟩
  | succ r ih=>
    cases u with
    | nil=>simp at le;omega
    | cons a l=>cases l with
      | nil=>simp at le;omega
      | cons b t=>
        have d:=List.nodup_cons.mp nd;have e:=List.nodup_cons.mp d.2
        have ab:a≠b:=fun z=>d.1 (z ▸ List.mem_cons_self ..)
        have an:a∉t:=fun m=>d.1 (List.mem_cons_of_mem b m)
        obtain ⟨sg,sp,mt,ac⟩:=ih t e.2 (by simp at le;omega)
        have notR(x y:V)(m:paired t x y):x≠a ∧ x≠b ∧ y≠a ∧ y≠b:=by have c:=sp _ _ m;exact ⟨fun v=>an (v ▸ c.1),fun v=>e.1 (v ▸ c.1),fun v=>an (v ▸ c.2),fun v=>e.1 (v ▸ c.2)⟩
        constructor
        · refine ⟨?_,?_⟩
          · rintro x (h|h);rcases h with ⟨i,j⟩|⟨i,j⟩;exact ab (i.symm.trans j);exact ab (j.symm.trans i);exact sg.1 x h
          · rintro x y (h|h);exact .inl ((ColourWords.hitSymm x y (a,b)).mp h);exact .inr (sg.2 _ _ h)
        refine ⟨?_,?_,?_⟩
        · rintro x y (h|h);rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
          exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sp _ _ h).1),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sp _ _ h).2)⟩
        · rintro x y z (p|p) (q|q)
          · unfold Pair at p q;rcases p with ⟨h,j⟩|⟨h,j⟩ <;> rcases q with ⟨i,k⟩|⟨i,k⟩ <;> simp_all
          · have n:=notR _ _ q;rcases p with ⟨h,_⟩|⟨h,_⟩;exact False.elim (n.1 h);exact False.elim (n.2.1 h)
          · have n:=notR _ _ p;rcases q with ⟨h,_⟩|⟨h,_⟩;exact False.elim (n.1 h);exact False.elim (n.2.1 h)
          · exact mt x y z p q
        · intro x m;rcases List.mem_cons.mp m with rfl|m;exact ⟨b,.inl (.inl ⟨rfl,rfl⟩)⟩
          rcases List.mem_cons.mp m with rfl|m;exact ⟨a,.inl (.inr ⟨rfl,rfl⟩)⟩
          obtain ⟨y,h⟩:=ac x m;exact ⟨y,.inr h⟩
theorem dominantLower(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):
    binom H.all.length (2*k)≤countS (allGraphs H.all H.nd) (fun G=>Feasible G n k ∧ (supportKey H.all G).length=2*k ∧ MatchingEdges G):=by
  classical
  let A:=subs H.all (2*k);let Gs:=A.map paired
  let P:=fun G=>Feasible G n k ∧ (supportKey H.all G).length=2*k ∧ MatchingEdges G
  let good:=(allGraphs H.all H.nd).filter (fun G=>@decide (P G) (Classical.propDecidable _))
  have describe(X:List V)(m:X∈A):Simple (paired X) ∧ MatchingEdges (paired X) ∧ supportKey H.all (paired X)=X:=by
    have h:=subsSound m;obtain ⟨sg,sp,mt,ac⟩:=pairedOn k X (h.1.nodup H.nd) h.2
    have eq(x:V):Active (paired X) x ↔ x∈X:=⟨fun ⟨y,e⟩=>(sp _ _ e).1,ac x⟩
    have e:supportKey H.all (paired X)=H.all.filter (fun x=>decide (x∈X)):=by apply List.filter_congr;intro x _;apply Bool.eq_iff_iff.mpr;simp [eq]
    exact ⟨sg,mt,e.trans (subsCanonical H.nd m)⟩
  have nd:Gs.Nodup:=by apply List.pairwise_map.mpr;apply (subsNodup H.nd _).imp_of_mem;intro X Y mx my ne hit;apply ne;exact (describe X mx).2.2.symm.trans ((congrArg (supportKey H.all) hit).trans (describe Y my).2.2)
  have sub:Gs⊆good:=by
    intro G m;obtain ⟨X,mx,rfl⟩:=List.mem_map.mp m
    obtain ⟨sg,mt,eq⟩:=describe X mx
    have sz:(supportKey H.all (paired X)).length=2*k:=(congrArg List.length eq).trans (subsSound mx).2
    exact List.mem_filter.mpr ⟨(allGraphsIff H.nd _).mpr ⟨sg,fun x y _=>⟨H.full x,H.full y⟩⟩,@decide_eq_true _ (Classical.propDecidable _) ⟨maxMatchFeasible H hk hn ord range sg mt sz,sz,mt⟩⟩
  have z:=size_le nd sub
  change binom H.all.length (2*k)≤good.length
  simpa only [Gs,A,List.length_map,subsCount] using z
#print axioms dominantLower
end A5.Components
