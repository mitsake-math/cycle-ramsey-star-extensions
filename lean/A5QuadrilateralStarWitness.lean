import A5QuadrilateralOreStar
namespace A5.Quad
set_option grind.warning false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V:Type} [DecidableEq V]
theorem fourStar (H:Host V){n:Nat}(big:6≤n)(order:H.all.length=n):
    Attains (fun (_ _:V)=>False) n 4 4:=by
  classical
  obtain ⟨v,mv,_⟩:=fresh (bans:=[]) H.nd (by simp;omega)
  obtain ⟨w,mw,wv⟩:=fresh (bans:=[v]) H.nd (by simp;omega)
  obtain ⟨x,mx,xx⟩:=fresh (bans:=[v,w]) H.nd (by simp;omega)
  obtain ⟨y,_,yy⟩:=fresh (bans:=[v,w,x]) H.nd (by simp;omega)
  simp at wv xx yy
  let R:Graph V:=fun i j=>i≠j ∧ ((i≠v ∧ j≠v) ∨ Pair v w i j)
  let B:Graph V:=fun i j=>i≠j ∧ ((i=v ∧ j≠w) ∨ (j=v ∧ i≠w))
  have sr:Simple R:=by
    refine ⟨fun i e=>e.1 rfl,?_⟩
    intro i j e
    unfold R Pair at *;grind
  have sb:Simple B:=by
    refine ⟨fun i e=>e.1 rfl,?_⟩
    intro i j e;unfold B at *;grind
  refine ⟨R,B,[y],[v,w,x],sr,sb,?_,?_,by simp;grind,rfl,?_,?_⟩
  · intro i j ne;unfold R B Pair;grind
  · intro i j;unfold R B Pair;grind
  · rintro ⟨c⟩
    have noneOff:=leafOff c none (some y) (fun i=>by cases i <;> simp [adjoin]) (fun i=>by cases i <;> simp [adjoin])
    have edge (i:Option V) (e:adjoin R [y] (some v) i):i=some w:=by
      cases i <;> simp [adjoin,R,Pair] at * <;> grind
    have vOff:=leafOff c (some v) (some w) edge (fun i e=>edge i ((simpAdjoin sr [y]).2 _ _ e))
    have nd:(none::some v::c.s).Nodup:=by simp [vOff,noneOff,c.nd]
    have le:=size_le nd (w:=(App.optionHost H).all) (fun z _=>(App.optionHost H).full z)
    simp [App.optionHost,c.len,order] at le;omega
  · rintro ⟨c⟩
    let G:=adjoin B [v,w,x]
    have sg:=simpAdjoin sb [v,w,x]
    have edge (i:Option V)(e:G (some w) i):i=none:=by
      cases i with
      | none=>rfl
      | some z=>simp [G,adjoin,B,wv] at e
    have out:=leafOff c (some w) none edge (fun i e=>edge i (sg.2 _ _ e))
    let K:Graph (Option V):=fun i j=>i≠some w ∧ j≠some w ∧ G i j
    have sk:Simple K:=⟨fun i h=>sg.1 _ h.2.2,fun i j h=>⟨h.2.1,h.1,sg.2 _ _ h.2.2⟩⟩
    have sub:Nonempty (Cycle K 4):=⟨⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,
      fun i m=>⟨fun e=>out (e ▸ m),fun e=>out (e ▸ c.inside _ m),c.edge i m⟩,c.cut⟩⟩
    have shape (i j:Option V) (iv:i≠some v)(jv:j≠some v)(g:K i j):Pair none (some x) i j:=by
      cases i <;> cases j <;> simp [K,G,adjoin,B,Pair] at * <;> grind
    apply awayNoFour sk (v:=some v) _ sub
    intro i j k iv jv kv p q
    have a:=shape _ _ iv jv p;have b:=shape _ _ iv kv q;unfold Pair at a b;grind
#print axioms fourStar
end A5.Quad
