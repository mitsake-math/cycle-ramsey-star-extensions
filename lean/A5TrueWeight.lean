import A5TWeight
import A5ErdosGallai
namespace A5.TCount
variable {V:Type}
theorem markedEdges {q m:Nat} (p:Split V q m) {e:Option (Mark V)} (ok:OK p e):
    edgeCount (isWild e) (p.u++p.x)=(match e with | none=>0 | some a=>if a.wild then 1 else 0):=by
  classical
  cases e with
  | none=>apply emptyEdgeCount; rintro i _ j _ ⟨_,h,_⟩;contradiction
  | some a=>
    cases w:a.wild with
    | false=>
      simp only [w,Bool.false_eq_true,↓reduceIte]
      apply emptyEdgeCount;rintro i _ j _ ⟨b,e,wi,_⟩;cases e;simp [w] at wi
    | true=>
      simp only [w,↓reduceIte]
      let L:=p.u++p.x
      let G:=isWild (some a)
      have xy:a.u≠a.x:=fun h=>(p.mem _).mp ok.2 (h ▸ ok.1)
      have nu:L.Nodup:=List.pairwise_append.mpr ⟨p.nu,p.nx,fun x mx y my e=>(p.mem _).mp my (e ▸ mx)⟩
      have ux:a.u∈L:=List.mem_append_left _ ok.1
      have xx:a.x∈L:=List.mem_append_right _ ok.2
      have p1:=List.perm_cons_erase ux
      have p2:=List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm xy)).mpr xx)
      let D:=(L.erase a.u).erase a.x
      have perm:L.Perm (a.u::a.x::D):=p1.trans (p2.cons _)
      have n:=perm.nodup_iff.mp nu
      have nox:a.x∉D:=(List.nodup_cons.mp (List.nodup_cons.mp n).2).1
      have nou:a.u∉D:=fun m=>(List.nodup_cons.mp n).1 (List.mem_cons_of_mem _ m)
      have eq (i j:V):G i j ↔ Pair a.u a.x i j:=by
        constructor
        · rintro ⟨b,h,_,pa⟩;cases h;exact pa
        · exact fun pa=>⟨a,rfl,w,pa⟩
      have sg:Simple G:=by
        refine ⟨fun i h=>?_,wildSymm _⟩
        rcases (eq _ _).mp h with h|h
        · exact xy (h.1.symm.trans h.2)
        · exact xy (h.2.symm.trans h.1)
      have noG (i j:V) (mj:j∈D):¬G i j:=by
        intro h;rcases (eq _ _).mp h with z|z
        · exact nox (z.2 ▸ mj)
        · exact nou (z.2 ▸ mj)
      have deg (i:V):degOn G i D=0:=by
        have em:D.filter (flagEdge G i)=[]:=by
          apply List.eq_nil_iff_forall_not_mem.mpr;intro j h
          exact noG _ _ (List.mem_filter.mp h).1 ((flagEdge_iff ..).mp (List.mem_filter.mp h).2)
        simp [degOn,em]
      have ec:edgeCount G D=0:=emptyEdgeCount (fun _ _ y my=>noG _ y my)
      have hit:flagEdge G a.u a.x=true:=(flagEdge_iff ..).mpr ((eq _ _).mpr (.inl ⟨rfl,rfl⟩))
      change edgeCount G L=1;rw [edgesPerm G sg perm]
      change degOn G a.u (a.x::D)+(degOn G a.x D+edgeCount G D)=1
      rw [degCons,hit,deg,deg,ec];rfl

theorem trueFixedWeight {q m:Nat} (p:Split V q m) (w:Nat):
   ((allMarks p.u p.x).map (fun e=>w^(edgeCount (isWild e) (p.u++p.x)))).sum=
      1+(1+w)*(q*m):=by
  have eq: (allMarks p.u p.x).map (fun e=>w^(edgeCount (isWild e) (p.u++p.x)))=(allMarks p.u p.x).map (wt w):=by
    apply List.map_inj_left.mpr
    intro e me;have ok:OK p e:=by
      cases e with| none=>trivial|some a=>exact (memSomeAllMarks _ _ _).mp me
    rw [markedEdges p ok]
    cases e with
    | none=>simp [wt]
    | some a=>cases h:a.wild <;> simp [wt,h]
  rw [eq,fixedWeight,p.lu,p.lx,Nat.mul_comm (1+w),Nat.mul_assoc]
#print axioms trueFixedWeight
end A5.TCount

