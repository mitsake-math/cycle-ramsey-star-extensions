import A5BridgeCuts
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
def powers {A:Type}:List A→List (List A)
  | []=>[[]]
  | a::l=>powers l++(powers l).map (a::·)
theorem powerSub {A:Type}{s u:List A}(m:s∈powers u):s.Sublist u:=by
  induction u generalizing s with
  | nil=>simpa [powers] using m
  | cons a l ih=>rcases List.mem_append.mp m with z|z;exact (ih z).cons a;obtain ⟨t,v,rfl⟩:=List.mem_map.mp z;exact (ih v).cons₂ a
theorem powerFilter{A:Type}(u:List A)(f:A→Bool):u.filter f∈powers u:=by
  induction u with|nil=>simp [powers]|cons a l ih=>cases e:f a <;> simp [powers,e,ih]
theorem powerND {A:Type}{u:List A}(nd:u.Nodup):(powers u).Nodup:=by
  induction u with
  | nil=>simp [powers]
  | cons a l ih=>
    obtain ⟨no,n⟩:=List.nodup_cons.mp nd;refine List.pairwise_append.mpr ⟨ih n,mapDistinct (fun x y e=>List.cons.inj e|>.2) (ih n),?_⟩
    intro x mx y my eq;obtain ⟨t,_,rfl⟩:=List.mem_map.mp my;exact no ((powerSub mx).subset (eq.symm ▸ List.mem_cons_self ..))
theorem powerCanon{A:Type}[DecidableEq A]{u s:List A}(nd:u.Nodup)(m:s∈powers u):u.filter (fun x=>decide (x∈s))=s:=by
  induction u generalizing s with
  | nil=>simp [powers] at m;subst s;rfl
  | cons a l ih=>
    obtain ⟨na,n⟩:=List.nodup_cons.mp nd;rcases List.mem_append.mp m with z|z
    · have no:a∉s:=fun w=>na ((powerSub z).subset w);simp [no,ih n z]
    · obtain ⟨t,mt,rfl⟩:=List.mem_map.mp z
      have eq:l.filter (fun x=>decide (x∈a::t))=l.filter (fun x=>decide (x∈t)):=by
        apply List.filter_congr;intro x mx;have ne:x≠a:=fun e=>na (e ▸ mx);simp [ne]
      rw [List.filter_cons_of_pos (by simp),eq,ih n mt]
def fromPairs(E:List (V×V)):Graph V:=fun a b=>∃e∈E,hit a b e
omit [DecidableEq V] in
theorem allKeysND{u:List V}(nd:u.Nodup):(edges u).Nodup:= by
  apply (keys nd).imp;intro a b h eq;subst b;exact h (.inl ⟨rfl,rfl⟩)
omit [DecidableEq V] in
theorem sameKey{u:List V}(nd:u.Nodup){e f:V×V}(me:e∈edges u)(mf:f∈edges u)(h:hit e.1 e.2 f):e=f:=by
  have gen(l:List (V×V))(p:l.Pairwise (fun x y=>¬hit x.1 x.2 y))(a b:V×V)(ma:a∈l)(mb:b∈l)(v:hit a.1 a.2 b):a=b:=by
    induction l with
    | nil=>simp at ma
    | cons c l ih=>
      obtain ⟨no,tail⟩:=List.pairwise_cons.mp p
      rcases List.mem_cons.mp ma with rfl|aa <;> rcases List.mem_cons.mp mb with rfl|bb
      · rfl
      · exact False.elim (no _ bb v)
      · exact False.elim (no _ aa ((hitTranspose ..).mp v))
      · exact ih tail aa bb
  exact gen _ (keys nd) _ _ me mf h
omit [DecidableEq V] in
theorem pairsSimple{u:List V}(nd:u.Nodup){E:List (V×V)}(m:E∈powers (edges u)):Simple (fromPairs E) ∧ Supported (fromPairs E) u:=by
  have sub: E⊆edges u:=(powerSub m).subset
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro a ⟨e,me,h⟩;have n:=keyNe nd (sub me);rcases h with ⟨b,c⟩|⟨b,c⟩;exact n (b.symm.trans c);exact n (c.symm.trans b)
  · rintro a b ⟨e,me,h⟩;exact ⟨e,me,(hitSymm ..).mp h⟩
  · rintro a b ⟨e,me,h⟩;have t:=keyMem (sub me);rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact t;exact ⟨t.2,t.1⟩
noncomputable def pickEdges(u:List V)(G:Graph V):List (V×V):=by classical exact (edges u).filter (fun e=>decide (G e.1 e.2))
theorem pickAfter{u:List V}(nd:u.Nodup){E:List (V×V)}(m:E∈powers (edges u)):pickEdges u (fromPairs E)=E:=by
  classical
  rw [←powerCanon (allKeysND nd) m]
  have cong:=powerCanon (allKeysND nd) m
  rw [cong];unfold pickEdges
  apply Eq.trans _ (powerCanon (allKeysND nd) m)
  apply List.filter_congr;intro e me;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨f,mf,h⟩;exact sameKey nd me ((powerSub m).subset mf) h ▸ mf
  · intro h;exact ⟨e,h,.inl ⟨rfl,rfl⟩⟩
omit [DecidableEq V] in
theorem afterPick{u:List V}{G:Graph V}(sg:Simple G)(sp:Supported G u):fromPairs (pickEdges u G)=G:=by
  classical funext a b;apply propext;constructor
  · rintro ⟨e,me,h⟩;have g: G e.1 e.2:=by simpa [pickEdges] using (List.mem_filter.mp me).2
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact g;exact sg.2 _ _ g
  · intro g;have ne:a≠b:=fun e=>sg.1 b (e ▸ g)
    obtain ⟨x,mx,h⟩:=keyCovers (sp _ _ g).1 (sp _ _ g).2 ne
    refine ⟨x,List.mem_filter.mpr ⟨mx,?_⟩,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [g]
    · simp [sg.2 _ _ g]
end A5.Components
