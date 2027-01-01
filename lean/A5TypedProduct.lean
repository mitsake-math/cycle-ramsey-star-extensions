import A5RegularSpectrum
namespace A5.Components
variable {V:Type} [DecidableEq V]
def TypedPair(P Q:Graph V→List V→Prop)(G:Graph V)(S T:List V):Prop:=
  Simple G ∧ SplitRegion G S T ∧ P (OnSet G S) S ∧ Q (OnSet G T) T
omit [DecidableEq V] in
theorem typedCells(P Q:Graph V→List V→Prop)(S T:List V)(off:∀x,x∈S→x∉T)
  (A B:List (Graph V))(na:A.Nodup)(nb:B.Nodup)
  (ap:∀C,C∈A ↔ Simple C ∧ Supported C S ∧ P C S)(bp:∀D,D∈B ↔ Simple D ∧ Supported D T ∧ Q D T):
  ∃F:List (Graph V),F.Nodup ∧ F.length=A.length*B.length ∧ ∀G,G∈F ↔ TypedPair P Q G S T:=by
  let F:=(cart A B).map (fun z=>JoinG z.1 z.2)
  have nF:F.Nodup:=by
    apply List.pairwise_map.mpr;apply (cartND na nb).imp_of_mem;intro x y mx my ne eq;apply ne
    obtain ⟨ax,bx⟩:=cartMem.mp mx;obtain ⟨ay,by'⟩:=cartMem.mp my
    have l:=projectJoin ((ap _).mp ax).2.1 ((bp _).mp bx).2.1 off;have r:=projectJoin ((ap _).mp ay).2.1 ((bp _).mp by').2.1 off
    exact Prod.ext (l.1.symm.trans ((congrArg (fun G=>OnSet G S) eq).trans r.1)) (l.2.symm.trans ((congrArg (fun G=>OnSet G T) eq).trans r.2))
  refine ⟨F,nF,by simp only [F,List.length_map,cart,flatLen,cartConst],?_⟩
  intro G;constructor
  · intro fg;obtain ⟨z,zz,rfl⟩:=List.mem_map.mp fg;obtain ⟨a,b⟩:=cartMem.mp zz
    obtain ⟨sc,su,p⟩:=(ap _).mp a;obtain ⟨sd,tu,q⟩:=(bp _).mp b
    have cut:=projectJoin su tu off
    exact ⟨⟨fun x h=>h.elim (sc.1 x) (sd.1 x),fun x y h=>h.elim (fun e=>.inl (sc.2 _ _ e)) (fun e=>.inr (sd.2 _ _ e))⟩,
      fun x y h=>h.elim (fun e=>.inl (su _ _ e)) (fun e=>.inr (tu _ _ e)),by rw [cut.1];exact p,by rw [cut.2];exact q⟩
  · rintro ⟨sg,s,p,q⟩;let R:=OnSet G S;let D:=OnSet G T
    have ar:R∈A:=(ap _).mpr ⟨simpleOnSet sg _,fun _ _ e=>⟨e.1,e.2.1⟩,p⟩
    have db:D∈B:=(bp _).mpr ⟨simpleOnSet sg _,fun _ _ e=>⟨e.1,e.2.1⟩,q⟩
    exact List.mem_map.mpr ⟨(R,D),cartMem.mpr ⟨ar,db⟩,joinSides s⟩
omit [DecidableEq V] in
theorem pConnected{G:Graph V}{T:List V}(p:IsPthree G T):ConnectedOn G T:=by
  classical
  obtain ⟨b,bm,rfl⟩:=p
  intro f inv x y xm ym
  have eq(v:V)(vm:v∈T):f v=f b:=by
    by_cases v=b
    · exact congrArg f (by assumption)
    · exact inv v b ⟨vm,bm,by assumption,.inr rfl⟩
  exact (eq x xm).trans (eq y ym).symm
theorem allConnectedThree(T:List V)(nd:T.Nodup)(sz:T.length=3):
  ∃F:List (Graph V),F.Nodup ∧ F.length=4 ∧ ∀G,G∈F ↔ Simple G ∧ Supported G T ∧ ConnectedOn G T:=by
  cases T with
  | nil=>simp at sz
  | cons a t=>
    obtain ⟨n,c⟩:=ordinaryConnectedCount a t nd
    refine ⟨_,n,c.trans ?_,connectedGraphsIff a t nd⟩
    change ordinaryC (a::t).length=4;rw [sz,cv3]
def NotP(G:Graph V)(T:List V):Prop:=ConnectedOn G T ∧ ¬IsPthree G T
theorem connectedNotPath(T:List V)(nd:T.Nodup)(sz:T.length=3):
  ∃F:List (Graph V),F.Nodup ∧ F.length=1 ∧ ∀G,G∈F ↔ Simple G ∧ Supported G T ∧ NotP G T:=by
  classical
  obtain ⟨C,nc,cl,ct⟩:=allConnectedThree T nd sz
  obtain ⟨P,np,pl,pt⟩:=familyThree T nd sz
  let F:=C.filter (fun G=>@decide (¬IsPthree G T) (Classical.propDecidable _))
  have eq(G:Graph V):G∈P ↔ G∈C ∧ IsPthree G T:=by
    rw [pt,ct];constructor
    · exact fun ⟨g,s,p⟩=>⟨⟨g,s,pConnected p⟩,p⟩
    · exact fun ⟨⟨g,s,_⟩,p⟩=>⟨g,s,p⟩
  have q:=countByEnumeration C nc (fun G=>IsPthree G T) P np eq
  have s:=countSplit C (fun G=>IsPthree G T) (fun G=>¬IsPthree G T) (fun _ _ p v=>v p)
  have all:countS C (fun G=>IsPthree G T ∨ ¬IsPthree G T)=C.length:=by
    apply countByEnumeration C nc _ C nc;intro G
    exact ⟨fun m=>⟨m,Classical.em _⟩,And.left⟩
  rw [all,cl,q,pl] at s
  have len:F.length=1:=by change countS C (fun G=>¬IsPthree G T)=1;omega
  refine ⟨F,nc.filter _,len,?_⟩;intro G;simp [F,ct,NotP,and_assoc]
#print axioms typedCells
#print axioms connectedNotPath
end A5.Components
