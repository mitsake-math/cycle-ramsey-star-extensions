import A5PrescribedLeaves
namespace A5.Components
variable {V:Type} [DecidableEq V]
def LeafGraft(G:Graph V)(L T:List V):Prop:=Simple G ∧ Supported G (L++T) ∧ ConnectedOn G (L++T) ∧
  ∀x,x∈L→∃b,b∈T ∧ G x b ∧ ∀z,G x z→z=b
theorem graftDelete{G:Graph V}{a b:V}{L T:List V}(nd:((a::L)++T).Nodup)(h:LeafGraft G (a::L) T)(e:G a b):
    LeafGraft (dropEdge G a b) L T:=by
  classical
  have off:a∉L++T:=(List.nodup_cons.mp nd).1
  obtain ⟨b',_,_,one⟩:=h.2.2.2 a List.mem_cons_self;have bb:=one b e
  have leaf(y:V)(f:G a y):y=b:=(one y f).trans bb.symm
  have room:ConnectedOn G (L++T):=fun f g x y mx my=>h.2.2.1 f g x y (List.mem_cons_of_mem _ mx) (List.mem_cons_of_mem _ my)
  have co:=(leafResidual h.1 e leaf off room).2
  have su:Supported (dropEdge G a b) (L++T):=by
    intro i j xy;have both:=h.2.1 _ _ xy.1
    have u:i≠a:=by intro q;subst i;exact xy.2 (.inl ⟨rfl,leaf _ xy.1⟩)
    have v:j≠a:=by intro q;subst j;exact xy.2 (.inr ⟨leaf _ (h.1.2 _ _ xy.1),rfl⟩)
    exact ⟨(List.mem_cons.mp both.1).resolve_left u,(List.mem_cons.mp both.2).resolve_left v⟩
  refine ⟨simpleDrop h.1 a b,su,co,?_⟩;intro x mx
  obtain ⟨c,mc,xc,uni⟩:=h.2.2.2 x (List.mem_cons_of_mem _ mx)
  have xa:x≠a:=fun eq=>off (eq ▸ List.mem_append_left _ mx)
  have ca:c≠a:=fun eq=>off (eq ▸ List.mem_append_right _ mc)
  exact ⟨c,mc,⟨xc,fun p=>p.elim (fun z=>xa z.1) (fun z=>ca z.2)⟩,fun j g=>uni j g.1⟩
omit [DecidableEq V] in
theorem graftGrow{G:Graph V}{a b:V}{L T:List V}(nd:((a::L)++T).Nodup)(mb:b∈T)(h:LeafGraft G L T):
    LeafGraft (addMate a b G) (a::L) T:=by
  classical
  let U:=L++T
  have off:a∉U:=(List.nodup_cons.mp nd).1;have bu:b∈U:=List.mem_append_right _ mb
  have ne:a≠b:=fun eq=>off (eq.symm ▸ bu)
  have newE:addMate a b G a b:=.inl (.inl ⟨rfl,rfl⟩)
  have sa:Simple (addMate a b G):=by
    constructor
    · rintro x (p|p);rcases p with ⟨m,n⟩|⟨m,n⟩;exact ne (m.symm.trans n);exact ne (n.symm.trans m);exact h.1.1 x p
    · rintro x y (p|p);exact .inl ((ColourWords.hitSymm x y (a,b)).mp p);exact .inr (h.1.2 _ _ p)
  have su:Supported (addMate a b G) (a::U):=by
    rintro x y ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|e)
    · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ bu⟩
    · exact ⟨List.mem_cons_of_mem _ bu,List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (h.2.1 _ _ e).1,List.mem_cons_of_mem _ (h.2.1 _ _ e).2⟩
  refine ⟨sa,su,?_,?_⟩
  · intro f inv x y mx my
    have red:Invariant G f:=fun i j e=>inv i j (.inr e)
    have zz(q:V)(m:q∈a::U):f q=f b:=by
      rcases List.mem_cons.mp m with rfl|z;exact inv _ _ newE;exact h.2.2.1 f red q b z bu
    exact (zz x mx).trans (zz y my).symm
  · intro x mx
    rcases List.mem_cons.mp mx with rfl|mx
    · refine ⟨b,mb,newE,?_⟩;rintro z ((p|p)|e);exact p.2;exact False.elim (ne p.1);exact False.elim (off (h.2.1 _ _ e).1)
    · obtain ⟨c,mc,xc,uni⟩:=h.2.2.2 x mx
      have xa:x≠a:=fun eq=>off (eq ▸ List.mem_append_left _ mx)
      have xb:x≠b:=(List.pairwise_append.mp (List.nodup_cons.mp nd).2).2.2 x mx b mb
      refine ⟨c,mc,.inr xc,?_⟩;rintro z ((p|p)|e);exact False.elim (xa p.1);exact False.elim (xb p.1);exact uni z e
omit [DecidableEq V] in
theorem graftErase{G:Graph V}{a b:V}{U:List V}(off:a∉U)(su:Supported G U):dropEdge (addMate a b G) a b=G:=by
  funext x y;apply propext
  exact ⟨fun h=>h.1.resolve_left h.2,fun e=>⟨.inr e,fun p=>p.elim (fun z=>off (z.1 ▸ (su _ _ e).1)) (fun z=>off (z.2 ▸ (su _ _ e).2))⟩⟩
#print axioms graftGrow
#print axioms graftDelete
end A5.Components
