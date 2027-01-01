import A5BipDensity
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V] {G : Graph V}

omit [DecidableEq V] in
theorem chainOnSupport {a b:V} {l U:List V} (p:Chain G a l b) (sub:(a::b::l)⊆U) :
    Chain (OnSet G U) a l b := by
  induction l generalizing a with
  | nil => exact ⟨sub (by simp),sub (by simp),p⟩
  | cons t l ih =>
    exact ⟨⟨sub (by simp),sub (by simp),p.1⟩,ih p.2 (by
      intro x mx;apply sub;simp only [List.mem_cons] at mx ⊢;grind)⟩

theorem closeSpansOutside {a b u:V} {S U:List V} (ns:S.Nodup) (sub:S⊆U) (mu:u∈U) (out:u∉S)
    (ua:G u a) (bu:G b u) (p:Spans G S a b) : Nonempty (Cycle (OnSet G U) (S.length+1)) :=by
  obtain ⟨l,ch,nd,cov⟩:=p
  have ss : (a::b::l)⊆U:=fun x m=>sub ((cov _).mp m)
  have ma:=ss (by simp : a∈a::b::l);have mb:=ss (by simp : b∈a::b::l)
  have pp:=permSameLength nd (fun x m=>(cov _).mp m) (Nat.le_antisymm (size_le nd (fun x m=>(cov _).mp m)) (size_le ns (fun x m=>(cov _).mpr m)))
  have eq:=pp.length_eq;simp only [List.length_cons] at eq
  have n : (a::(l++[b])).Nodup:=by
    obtain ⟨nn,nl⟩:=List.nodup_cons.mp nd
    obtain ⟨bb,nl⟩:=List.nodup_cons.mp nl
    simp only [List.nodup_cons,List.mem_cons,not_or] at nn
    exact List.nodup_cons.mpr ⟨by simp [nn.1,nn.2],List.pairwise_append.mpr ⟨nl,by simp,by
      intro i mi j mj; simp at mj;subst j;intro eq;exact bb (eq ▸ mi)⟩⟩
  have h:=chainOnSupport ch ss
  have q:=chainAdd h (l:=l) (w:=[]) (show Chain (OnSet G U) b [] u from ⟨mb,mu,bu⟩)
  apply closeChain (a:=u) (l:=a::(l++[b])) _ _ (by omega)
  · exact ⟨⟨mu,ma,ua⟩,q⟩
  · apply List.nodup_cons.mpr;refine ⟨?_,n⟩
    intro m;apply out;apply (cov _).mp
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m ⊢;grind
  · simp;omega

theorem detourAcrossBip (sg:Simple G) {A B U:List V} {a b u:V} (na:A.Nodup) (nb:B.Nodup)
    (dis:∀t,t∈A → t∉B) (ia:IndependentOn G A) (ib:IndependentOn G B)
    (sub:A++B⊆U) (mu:u∈U) (out:u∉A++B) (ma:a∈A) (mb:b∈B) (ua:G u a) (ub:G u b)
    (le:B.length≤A.length) (dense:(A.length+B.length-1)*(A.length+B.length-1)+4<4*edgeCount G (A++B)) :
    Nonempty (Cycle (OnSet G U) (2*B.length+1)) :=by
  have bd:=bipMissingBudget le (bipEdgesPlusMissing ia ib) dense
  obtain ⟨T,nt,mt,lt,st⟩:=equalSubside na ma (n:=B.length) (by omega) le
  have m:=missedMonotoneRows (G:=G) (B:=B) nt st
  have td (t:V) (h:t∈T) : t∉B:=dis t (st h)
  have path:=denseBalancedPath sg nt nb td (fun i mi j mj=>ia i (st mi) j (st mj)) ib lt (by omega) mt mb
  have subs:T++B⊆A++B:=by
    intro t h;exact List.mem_append.mpr ((List.mem_append.mp h).imp_left (fun q=>st q))
  have n: (T++B).Nodup:=List.pairwise_append.mpr ⟨nt,nb,fun i mi j mj e=>td i mi (e ▸ mj)⟩
  have c:=closeSpansOutside n (fun _ h=>sub (subs h)) mu (fun h=>out (subs h)) ua (sg.2 _ _ ub) path
  simpa [List.length_append,lt,Nat.two_mul] using c
#print axioms detourAcrossBip
end A5


