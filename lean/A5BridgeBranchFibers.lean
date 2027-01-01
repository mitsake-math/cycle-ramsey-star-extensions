import A5BridgeFiniteCounting
namespace A5.BridgeTree
open Components TCount
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def Conn (X:List V)(C:Graph V):Prop:=Simple C ∧ Supported C X ∧ ConnectedOn C X
theorem countedConn (X:List V)(nx:X.Nodup)(pos:0<X.length):Counted (Conn X) (ordinaryC X.length):=by
  cases X with
  | nil=>simp at pos
  | cons a l=>obtain ⟨nd,sz⟩:=ordinaryConnectedCount a l nx;exact ⟨_,nd,sz,connectedGraphsIff a l nx⟩
abbrev PartData (V:Type):=Graph V × ((V×V)×Marks V)
def fromPart (p:PartData V):Marks V:=addMark p.1 p.2.1.1 p.2.1.2 p.2.2
def PartOk(K Y X:List V)(p:PartData V):Prop:=Conn X p.1 ∧ (p.2.1.1∈X ∧ p.2.1.2∈K) ∧ Marked K (rest Y X) p.2.2
theorem partInjective{K Y X:List V}(sub:X⊆Y){p q:PartData V}(p0:PartOk K Y X p)(q0:PartOk K Y X q)
    (eq:fromPart p=fromPart q):p=q:=by
  rcases p with ⟨C,⟨a,u⟩,R⟩;rcases q with ⟨D,⟨b,v⟩,U⟩
  obtain ⟨⟨_,sc,_⟩,⟨ax,_⟩,sr⟩:=p0;obtain ⟨⟨_,sd,_⟩,⟨bx,_⟩,ss⟩:=q0
  change addMark C a u R=addMark D b v U at eq
  obtain ⟨r,_⟩:=addRecovers sub sc sr (u:=u) ax
  obtain ⟨s,unique⟩:=addRecovers sub sd ss (u:=v) bx
  have same: C=D:=(addGeometry sub sc sr a u).2.1.symm.trans ((congrArg (fun m:Marks V=>OnSet m.1 X) eq).trans (addGeometry sub sd ss b v).2.1)
  have tail:R=U:=r.symm.trans ((congrArg (fun m=>subMark m (rest Y X)) eq).trans s)
  have edge:(addMark C a u R).2 a u:=.inl ⟨rfl,rfl⟩
  obtain ⟨h,j⟩:=unique a u ax (eq ▸ edge)
  cases same;cases tail;cases h;cases j;rfl
theorem partCount{t:V}{l K:List V}(nd:(t::l).Nodup)(nk:K.Nodup)(X:Key t l){z:Nat}
    (tail:Counted (Marked K (rest (t::l) X.val)) z):
    Counted (fun m:Marks V=>Marked K (t::l) m ∧ reach m.1 t (t::l)=X.val)
    (ordinaryC X.val.length*((X.val.length*K.length)*z)):=by
  have pos:=List.length_pos_of_mem (anchoredSize (valid X)).2.1
  have base:Counted (PartOk K (t::l) X.val) _:=countedProd (countedConn _ (insideND X nd) pos)
     (countedProd (countedProd (countedList (insideND X nd)) (countedList nk)) tail)
  apply countedMap base fromPart
  · intro p h;obtain ⟨⟨s,su,co⟩,⟨a,u⟩,m⟩:=h
    exact ⟨addValid (incl X) s su co m a u,addKey nd X s su co m _ _⟩
  · intro p q hp hq;exact partInjective (incl X) hp hq
  · intro m hp;obtain ⟨hm,k⟩:=hp
    have h:=splitMarks hm (show t∈t::l by simp);dsimp only at h;rw [k] at h
    obtain ⟨a,u,ax,uk,co,q,f⟩:=h
    exact ⟨(OnSet m.1 X.val,(a,u),subMark m (rest (t::l) X.val)),
      ⟨⟨simpleOnSet hm.simple _,fun _ _ e=>⟨e.1,e.2.1⟩,co⟩,⟨ax,uk⟩,q⟩,f⟩
theorem zeroMarks (K:List V):Counted (Marked K ([]:List V)) 1:=by
  let z:Marks V:=(fun _ _=>False,fun _ _=>False)
  have gz:Marked K [] z:=⟨⟨fun _ h=>h,fun _ _ h=>h⟩,fun _ _ e=>e.elim,fun _ _ e=>e.elim,fun _ h=>by simp at h,fun _ _ _ _ e=>e.elim⟩
  refine ⟨[z],by simp,rfl,?_⟩;intro m;simp only [List.mem_singleton];constructor
  · intro eq;exact eq ▸ gz
  · intro h;apply Prod.ext
    · funext x y;apply propext;exact ⟨fun e=>List.not_mem_nil (h.supp _ _ e).1,False.elim⟩
    · funext x y;apply propext;exact ⟨fun e=>List.not_mem_nil (h.cross _ _ e).1,False.elim⟩
#print axioms partCount
#print axioms zeroMarks
end A5.BridgeTree
