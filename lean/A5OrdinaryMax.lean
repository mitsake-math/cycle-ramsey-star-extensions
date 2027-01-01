import A5PenModel
namespace A5
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem emptySimple : Simple (fun (_ _:V)=>False):=⟨fun _ e=>e,fun _ _ e=>e⟩
/-- The maximum safe number of attachments on the specified critical-size
host, for empty prescribed graph. One more attachment is the star threshold
relative to this host; no separate odd/even critical order claim is implied. -/
theorem ordinaryMaximumFromPenultimate (H:Host V) {n k:Nat} (hk:3≤k) (hn:2*k≤n)
    (order:H.all.length=CriticalSize n k) (pen:DensePenultimateInput V) :
    Maximum (fun (_ _:V)=>False) n (2*k) (if n%2=1 ∧ n≤3*k then 2*k else k+2) :=by
  let F:Graph V:=fun _ _=>False
  have main:=mainFromPenultimate H (F:=F) emptySimple hk hn order pen
  have cap:n-1≤H.all.length:=by
    rw [order];unfold CriticalSize;split <;> omega
  obtain ⟨z,_⟩:=List.exists_mem_of_length_pos (l:=H.all) (by omega)
  have single:Single F:=⟨z,z,fun _ _ e=>False.elim e⟩
  have rank:RankTest F (n-2):=.inl ⟨id,H.all,fun _ _ e=>False.elim e,H.nd,fun _ _ _ _ h=>h,by omega⟩
  have support:SmallSupport F (n-1):=⟨H.all,H.nd,cap,fun _ _ _ e=>e⟩
  by_cases odd:n%2=1 ∧ n≤3*k
  · rw [if_pos odd];by_cases lt:n<3*k
    · exact (main.1 ⟨odd.1,lt⟩).2 single
    · exact (main.2 (fun p=>lt p.2)).2.1 ⟨odd.1,by omega,single⟩
  · rw [if_neg odd]
    have notSmall : ¬(n%2=1 ∧ n<3*k):=fun h=>odd ⟨h.1,by omega⟩
    have notEq : ¬(n%2=1 ∧ n=3*k ∧ Single F):=fun h=>odd ⟨h.1,by omega⟩
    exact ((main.2 notSmall).2.2 notEq rank).1 support
#print axioms ordinaryMaximumFromPenultimate
end A5


