import A5PerfectPair
namespace A5.Components
variable {V:Type} [DecidableEq V]
def oddProduct:Nat→Nat|0=>1|k+1=>(2*k+1)*oddProduct k
theorem attachUnique{A:Type}{L:List A}(h:L.Nodup):L.attach.Nodup:=by
  have q:List.Pairwise (fun x y:{a // a∈L} => x.val≠y.val) L.attach:=List.pairwise_map.mp (by simpa using h : (L.attach.map Subtype.val).Nodup)
  exact q.imp (fun ne e=>ne (congrArg Subtype.val e))
theorem flatLen {A B:Type}(l:List A)(f:A→List B):(l.flatMap f).length=(l.map (fun x=>(f x).length)).sum:=by
  induction l with|nil=>rfl|cons a l ih=>simp [ih]
theorem perfectCount(k:Nat)(u:List V)(nd:u.Nodup)(le:u.length=2*k):(perfects u nd).length=oddProduct k:=by
  classical
  induction k generalizing u with
  | zero=>
    have eq:u=[]:=List.length_eq_zero_iff.mp (by omega);subst u
    have cap: (perfects ([]:List V) nd).length≤1:=by
      have h:=List.length_filter_le (fun G:Graph V=>decide (MatchingEdges G ∧ NoIsolates G ([]:List V))) (allGraphs [] nd)
      have s: (allGraphs ([]:List V) nd).length=1:=(allGraphsSize nd).2
      change (List.filter _ (allGraphs [] nd)).length≤1;apply Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq s)
    have mem:paired ([]:List V)∈perfects _ nd:=(perfectsIff ..).mpr (pairedOn 0 [] nd rfl)
    have pos:=List.length_pos_of_mem mem;change _=1;omega
  | succ k ih=>
    cases u with
    | nil=>simp at le;omega
    | cons a l=>
      have nl: l.Nodup:=(List.nodup_cons.mp nd).2
      let cell(b:{v//v∈l}):List (Graph V):=(perfects (l.erase b.val) (nl.erase _)).map (addMate a b.val)
      have ax(b:{v//v∈l})(G:Graph V):G∈cell b ↔ Perfect G (a::l) ∧ G a b.val:=by
        constructor
        · intro g;obtain ⟨R,m,rfl⟩:=List.mem_map.mp g
          exact ⟨growPerfect nd b.property ((perfectsIff ..).mp m),.inl (.inl ⟨rfl,rfl⟩)⟩
        · rintro ⟨good,e⟩;exact List.mem_map.mpr ⟨_,(perfectsIff ..).mpr (shrinkPerfect nd b.property good e),removeAdd good.1 e⟩
      have nc(b:{v//v∈l}):(cell b).Nodup:=by
        apply List.pairwise_map.mpr;apply (perfectsND _).imp_of_mem;intro x y mx my ne eq;apply ne
        have s:=congrArg (fun G=>dropEdge G a b.val) eq
        change dropEdge (addMate a b.val x) a b.val=dropEdge (addMate a b.val y) a b.val at s
        rwa [addRemove nd b.property ((perfectsIff ..).mp mx).2.1,addRemove nd b.property ((perfectsIff ..).mp my).2.1] at s
      let flat:=l.attach.flatMap cell
      have nf:flat.Nodup:=by
        refine List.pairwise_flatMap.mpr ⟨fun x _=>nc x,?_⟩;apply (attachUnique nl).imp
        intro b c ne G g D d eq;subst D
        obtain ⟨mx,ab⟩:=(ax b G).mp g;obtain ⟨_,ac⟩:=(ax c G).mp d
        exact ne (Subtype.ext (mx.2.2.1 a _ _ ab ac))
      have mem(G:Graph V):G∈flat ↔ G∈perfects (a::l) nd:=by
        rw [perfectsIff];constructor
        · intro m;obtain ⟨b,_,h⟩:=List.mem_flatMap.mp m;exact ((ax b G).mp h).1
        · intro g;obtain ⟨b,e⟩:=g.2.2.2 a List.mem_cons_self
          have mb:b∈l:=(List.mem_cons.mp (g.2.1 _ _ e).2).resolve_left (fun z=>g.1.1 a (z ▸ e))
          exact List.mem_flatMap.mpr ⟨⟨b,mb⟩,List.mem_attach ..,(ax _ G).mpr ⟨g,e⟩⟩
      have sz:flat.length=(perfects (a::l) nd).length:=Nat.le_antisymm (size_le nf (fun x m=>(mem x).mp m)) (size_le (perfectsND _) (fun x m=>(mem x).mpr m))
      have vl(b:{v//v∈l}):(cell b).length=oddProduct k:=by
        unfold cell;rw [List.length_map];apply ih
        have e:=List.length_erase_of_mem b.property;simp only [List.length_cons] at le;omega
      rw [←sz];change (l.attach.flatMap cell).length=_;rw [flatLen];simp only [vl,cartConst,List.length_attach];change l.length*oddProduct k=(2*k+1)*oddProduct k
      congr 1;simp only [List.length_cons] at le;omega
#print axioms perfectCount
end A5.Components
