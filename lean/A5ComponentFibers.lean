import A5LocalWords
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
def keysOf (a:V)(l:List V):List (List V):=(List.range (l.length+1)).flatMap (anchored a l)
omit [DecidableEq V] in
theorem keyIff {a:V}{l X:List V}:X∈keysOf a l ↔ X∈anchored a l (X.length-1):=by
  constructor
  · intro h;obtain ⟨j,_,q⟩:=List.mem_flatMap.mp h;have sz:=(anchoredSize q).1;simpa [sz] using q
  · intro h;have z:=anchoredSize h;have sz:=z.2.2.length_le
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by simp at sz;omega),h⟩
omit [DecidableEq V] in
theorem keysND {a:V}{l:List V}(n:(a::l).Nodup):(keysOf a l).Nodup:=by
  refine List.pairwise_flatMap.mpr ⟨fun _ _=>anchoredNodup n,?_⟩
  refine List.nodup_range.imp (fun ne x hx y hy eq=>ne ?_)
  have u:=(anchoredSize hx).1;have v:=(anchoredSize hy).1;subst y;omega
noncomputable def connL (a:V)(u:List V)(nd:u.Nodup):List (Tmpl u):=by
  classical exact (allT u nd).filter (fun t=>decide (∀x,x∈u→Walk t.red a x))
theorem memConn {a:V}{u:List V}{nd:u.Nodup}{t:Tmpl u}:t∈connL a u nd ↔ ∀x,x∈u→Walk t.red a x:=by
  classical simp [connL,allMem]
theorem connND {a:V}{u:List V}{nd:u.Nodup}:(connL a u nd).Nodup:=(allND nd).sublist List.filter_sublist
abbrev Key (a:V)(l:List V):= {X // X∈keysOf a l}
def valid {a:V}{l:List V}(X:Key a l): X.val∈anchored a l (X.val.length-1):=keyIff.mp X.property
def incl {a:V}{l:List V}(X:Key a l): X.val⊆a::l:=(anchoredSize (valid X)).2.2.subset
def insideND {a:V}{l:List V}(X:Key a l)(nd:(a::l).Nodup): X.val.Nodup:=(anchoredSize (valid X)).2.2.nodup nd
def outsideND {a:V}{l:List V}(X:Key a l)(nd:(a::l).Nodup): (rest (a::l) X.val).Nodup:=nd.sublist List.filter_sublist
noncomputable def cell {a:V}{l:List V}(nd:(a::l).Nodup)(X:Key a l):List (Tmpl (a::l)):=
  (connL a X.val (insideND X nd)).flatMap (fun L=>(allT _ (outsideND X nd)).map (join (incl X) L))
theorem cellIff {a:V}{l:List V}{nd:(a::l).Nodup}{X:Key a l}{t:Tmpl (a::l)}:
    t∈cell nd X ↔ blockOf t a=X.val:=by
  constructor
  · intro h;obtain ⟨L,m,u⟩:=List.mem_flatMap.mp h;obtain ⟨R,_,rfl⟩:=List.mem_map.mp u
    exact joinedKey (incl X) (anchoredCanonical nd (valid X)) (anchoredSize (valid X)).2.1 L R (memConn.mp m)
  · intro eq;rcases X with ⟨Z,hZ⟩;change blockOf t a=Z at eq;subst Z
    let L:=(take t).left;let R:=(take t).right
    exact List.mem_flatMap.mpr ⟨L,memConn.mpr (take t).connected,List.mem_map.mpr ⟨R,allMem _ _,combineTake t⟩⟩
theorem cellND {a:V}{l:List V}{nd:(a::l).Nodup}(X:Key a l):(cell nd X).Nodup:=by
  classical
  refine List.pairwise_flatMap.mpr ⟨fun L _=>mapDistinct ?_ (allND _),?_⟩
  · intro r s e;have h:=congrArg (fun t:Tmpl (a::l)=>t.restrict (rest (a::l) X.val) (fun _ m=>(restIff.mp m).1)) e
    exact (rightInverse (incl X) L r).symm.trans (h.trans (rightInverse (incl X) L s))
  · apply (connND (a:=a) (nd:=insideND X nd)).imp;intro L M ne x mx y my eq
    obtain ⟨R,_,rfl⟩:=List.mem_map.mp mx;obtain ⟨S,_,rfl⟩:=List.mem_map.mp my
    have h:=congrArg (fun t:Tmpl (a::l)=>t.restrict X.val (incl X)) eq
    exact ne ((leftInverse (incl X) L R).symm.trans (h.trans (leftInverse (incl X) M S)))
#print axioms cellIff
#print axioms cellND
end A5.Components
