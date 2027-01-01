import A5Spanning
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
/-- A Hamilton-connected block has at most one same-colour incident
edge from any one exterior point when the one-longer cycle is excluded. -/
theorem rawFromSpans (H : Host V) {G : Graph V} (sg : Simple G) {n k : Nat} (hn : 3≤n)
    (ord : H.all.length=n-1+(k-1)) (U : List V) (nd : U.Nodup) (len : U.length=n-1)
    (span : ∀ a b,a∈U → b∈U → a≠b → Spans G U a b) (ban : ¬Nonempty (Cycle G n)) :
    Nonempty (RawLarge G n k) := by
  obtain ⟨X,nx,lx,mem⟩ := outside H nd
  let p : Split V (n-1) (k-1) := ⟨U,X,len,by omega,nd,nx,mem⟩
  refine ⟨⟨p,?_⟩⟩
  intro x mx a b ma mb xa xb
  apply Classical.byContradiction; intro ab
  have fresh := (mem x).mp mx
  obtain ⟨l,walk,nw,full⟩ := span a b ma mb ab
  have one := size_le nd (w:=a::b::l) (fun i mi => (full i).mpr mi)
  have two := size_le nw (w:=U) (fun i mi => (full i).mp mi)
  have no : x∉a::b::l := fun m => fresh ((full x).mp m)
  have nn : (b::x::a::l).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nw no ⊢; repeat' constructor <;> grind
  apply ban; exact closeChain nn (by simp at one two ⊢; omega) hn ⟨sg.2 _ _ xb,xa,walk⟩

/-- Equal targets, large-neighbourhood case with no cyclic adjacency
between the chosen outside neighbourhood and any exterior neighbourhood:
construct a blue rather than red raw partition. -/
theorem noAdjacentTripleRaw {R B : Graph V} {m : Nat} (h : DFrame R B m) (H : Host V)
    (ord : H.all.length=3*m+1) {x a b d : V} (mx : x∈h.X)
    (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆h.c.s) (red : ∀ i,i∈[a,b,d] → R x i)
    (no : NoNextOutside h x) : Nonempty (RawLarge B (2*m+2) (m+1)) := by
  obtain ⟨T,nt,st,lt,ind,un⟩ := noNextBase h mx nd mem red no
  obtain ⟨y,my,yx'⟩ := fresh (bans:=[x]) h.nx (by have := h.hm; simp [h.lx]; omega)
  obtain ⟨z,mz,zxy⟩ := fresh (bans:=[x,y]) h.nx (by have := h.hm; simp [h.lx]; omega)
  have yx : y≠x := by simpa using yx'
  have zx : z≠x ∧ z≠y := by simpa using zxy
  have together (i j : V) (mi : i∈T) (mj : j∈T) (_ : i≠j) : ∃ t,t∈h.X ∧ R t i ∧ R t j := by
    have h1 (t : V) (mt : t∈T) := ((un x y mx my (Ne.symm yx) t).mp mt).2
    have h2 (t : V) (mt : t∈T) := ((un x z mx mz (Ne.symm zx.1) t).mp mt).2
    have h3 (t : V) (mt : t∈T) := ((un y z my mz (Ne.symm zx.2) t).mp mt).2
    have li := h1 i mi; have lj := h1 j mj; have ui := h2 i mi; have uj := h2 j mj
    have vi := h3 i mi; have vj := h3 j mj
    by_cases good : R x i ∧ R x j
    · exact ⟨x,mx,good⟩
    by_cases g : R y i ∧ R y j
    · exact ⟨y,my,g⟩
    exact ⟨z,mz,by grind⟩
  let W := h.c.s.filter (fun t => decide (t∉T))
  have mw (i : V) : i∈W ↔ i∈h.c.s ∧ i∉T := by simp [W]
  have nw : W.Nodup := h.c.nd.sublist List.filter_sublist
  obtain ⟨u,v,mu,mv,uv,lw,f⟩ := blueCoreOneFault h T nt st lt ind together
  change W.length=m+1 at lw
  have dis (i : V) (mi : i∈h.X) : i∉W := fun mt => h.off i mi ((mw i).mp mt).1
  have cross (i j : V) (mi : i∈W) (mj : j∈h.X) : B i j := by
    obtain ⟨ic,notT⟩ := (mw i).mp mi
    obtain ⟨j',mj',neq⟩ := fresh (bans:=[j]) h.nx (by have := h.hm; simp [h.lx]; omega)
    have ne : j≠j' := by simpa [ne_comm] using neq
    exact h.sb.2 _ _ ((h.cover j i (fun e => dis j mj (e ▸ mi))).resolve_left
      (fun r => notT ((un j j' mj mj' ne i).mpr ⟨ic,.inl r⟩)))
  have nu : (W++h.X).Nodup := List.pairwise_append.mpr ⟨nw,h.nx,fun i mi j mj eq => dis j mj (eq ▸ mi)⟩
  apply rawFromSpans H (n:=2*m+2) (k:=m+1) h.sb (by have := h.hm; omega) (by omega) (W++h.X) nu (by simp [lw,h.lx]; omega) _ h.ban
  intro a b ma mb ab
  exact oneFaultJoin h.sb nw h.nx dis cross (by rw [h.lx,lw]) (by rw [h.lx]; exact h.hm) mu mv uv f ma mb ab
#print axioms noAdjacentTripleRaw
end A5
