import A5FixedWeight
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem singletonOnly {A:Type}(fallback:A)(l:List A)(bound:l.length≤1):∃a,∀x,x∈l→x=a:=by
  cases l with
  | nil=>exact ⟨fallback,by simp⟩
  | cons x l=>cases l with|nil=>exact ⟨x,by simp⟩|cons y ys=>simp at bound
omit [DecidableEq V] in
theorem boundOfOnly {A:Type}(l:List A)(nd:l.Nodup)(a:A)(h:∀x,x∈l→x=a):l.length≤1:=by
  classical
  have z:=size_le nd (w:=[a]) (fun x m=>by simp [h x m]);simpa using z
omit [DecidableEq V] in
theorem smallDegree (fallback:V)(l:List V)(nd:l.Nodup)(G:Graph V)(z:V):
    degOn G z l≤1 ↔ ∃t,∀i,i∈l→G z i→i=t:=by
  classical
  constructor
  · intro b;obtain ⟨a,h⟩:=singletonOnly fallback (l.filter (flagEdge G z)) b
    exact ⟨a,fun i m e=>h i (List.mem_filter.mpr ⟨m,(flagEdge_iff ..).mpr e⟩)⟩
  · rintro ⟨a,h⟩;apply boundOfOnly _ (nd.sublist List.filter_sublist) a
    intro i m;obtain ⟨mi,f⟩:=List.mem_filter.mp m;exact h i mi ((flagEdge_iff ..).mp f)
omit [DecidableEq V] in
theorem smallEdges (x:V)(l:List V)(nd:l.Nodup)(G:Graph V)(sg:Simple G): edgeCount G l≤1 ↔ ∃a b,∀i j,i∈l→j∈l→G i j→Pair a b i j:=by
  classical
  let es:=(edges l).filter (fun e=>flagEdge G e.1 e.2)
  have count:es.length=edgeCount G l:=countEdgeKeys .. 
  have esND: es.Pairwise (fun e f=>¬hit e.1 e.2 f):=(keys nd).sublist List.filter_sublist
  constructor
  · intro b;obtain ⟨e,alone⟩:=singletonOnly (x,x) es (by omega)
    refine ⟨e.1,e.2,?_⟩;intro i j mi mj eij;have ne:i≠j:=fun s=>sg.1 _ (s ▸ eij)
    obtain ⟨p,mp,hh⟩:=keyCovers mi mj ne
    have m:p∈es:=List.mem_filter.mpr ⟨mp,(flagEdge_iff ..).mpr ((labelInvariant sg hh).mpr eij)⟩
    exact alone p m ▸ hh
  · rintro ⟨a,b,only⟩
    have h(e:V×V)(m:e∈es):hit e.1 e.2 (a,b):=by
      obtain ⟨me,ed⟩:=List.mem_filter.mp m;obtain ⟨ix,jx⟩:=keyMem me;exact only _ _ ix jx ((flagEdge_iff ..).mp ed)
    have bad(e f:V×V)(me:e∈es)(mf:f∈es):hit e.1 e.2 f:=by
      have en:=h e me;have fn:=h f mf
      rcases e with ⟨i,j⟩;rcases f with ⟨v,w⟩;change Pair a b i j at en;change Pair a b v w at fn
      unfold Pair at en fn;rcases en with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases fn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hit,Pair]
    rw [←count]
    cases q:es with|nil=>simp|cons e tail=>cases tail with
      | nil=>simp
      | cons f more=>
        have m:e∈es:=by rw [q];simp
        have n:f∈es:=by rw [q];simp
        rw [q] at esND;exact False.elim ((List.pairwise_cons.mp esND).1 f (List.mem_cons_self ..) (bad e f m n))
#print axioms smallEdges
#print axioms smallDegree
end A5.Components
