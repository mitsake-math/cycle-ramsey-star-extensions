import A5OrbitTally
namespace A5.FiniteCheck
open Components Equality BridgeTree
set_option linter.unusedSectionVars false
variable {V:Type}[DecidableEq V]
def SameGraph(G D:Graph V):Prop:=∃e:Relabel V V,Preserves e G D
noncomputable def invF(f:V→V)(b:Bijective f)(y:V):V:=Classical.choose (b.2 y)
theorem finv(f:V→V)(b:Bijective f)(y:V):f (invF f b y)=y:=Classical.choose_spec (b.2 y)
theorem invf(f:V→V)(b:Bijective f)(x:V):invF f b (f x)=x:=b.1 _ _ (finv f b (f x))
def compBij{f t:V→V}(a:Bijective f)(b:Bijective t):Bijective (fun x=>f (t x)):=by
  refine ⟨fun x y eq=>b.1 _ _ (a.1 _ _ eq),?_⟩
  intro y;obtain ⟨v,rfl⟩:=a.2 y;obtain ⟨u,rfl⟩:=b.2 v;exact ⟨u,rfl⟩
theorem invBij{f:V→V}(b:Bijective f):Bijective (invF f b):=by
  refine ⟨?_,fun y=>⟨f y,invf f b y⟩⟩
  intro x y z;exact (finv f b x).symm.trans ((congrArg f z).trans (finv f b y))
noncomputable def push(G:Graph V)(f:V→V):Graph V:=by
  classical exact if b:Bijective f then (fun x y=>G (invF f b x) (invF f b y)) else G
theorem pushRel(G:Graph V)(f:V→V)(b:Bijective f)(x y:V):push G f (f x) (f y) ↔ G x y:=by
  classical simp [push,b,invf]
theorem pushIff(G D:Graph V){f:V→V}(b:Bijective f):push G f=D ↔ ∀x y,G x y ↔ D (f x) (f y):=by
  constructor
  · rintro rfl x y;exact (pushRel G f b x y).symm
  · intro h;funext x y;apply propext
    obtain ⟨x,rfl⟩:=b.2 x;obtain ⟨y,rfl⟩:=b.2 y;exact (pushRel G f b x y).trans (h x y)
theorem simplePush{G:Graph V}(sg:Simple G){f:V→V}(b:Bijective f):Simple (push G f):=by
  classical
  simp only [push,dif_pos b,Simple];exact ⟨fun x=>sg.1 _,fun x y=>sg.2 _ _⟩
theorem allMaps(H:Host V):Counted (@Bijective V) (fac H.all.length):=by
  let al:List (V×V)→V→V→Bool:=fun _ _ _=>true
  have ch(P:List (V×V))(Z:List (V×V)):chain al P Z:=by
    induction Z generalizing P with|nil=>trivial|cons e Z ih=>exact ⟨rfl,ih _⟩
  have q:=countMaps H H.all (.refl _) al (fun _=>True) (fun f _=>⟨fun _=>True.intro,fun _=>ch _ _⟩)
  rw [wordsFree al H.all H.all H.nd rfl [] (fun _ _ _ _ _=>rfl)] at q
  simpa only [and_true] using q
theorem fiberSize(H:Host V)(g:BGraph V)(sg:Simple (rel g)){D:Graph V}(iso:SameGraph (rel g) D):
    Counted (fun f=>Bijective f ∧ push (rel g) f=D) (substitutions H g g):=by
  obtain ⟨e,p⟩:=iso
  have eb:Bijective e.f:=⟨e.inj,e.onto⟩
  apply countedMap (substitutionCount H g g sg sg) (fun f x=>e.f (f x))
  · rintro f ⟨bf,pf⟩
    exact ⟨compBij eb bf,(pushIff _ _ (compBij eb bf)).mpr (fun x y=>(Bool.eq_iff_iff.mp (pf x y)).trans (p _ _))⟩
  · intro x y _ _ eq;funext z;exact e.inj _ _ (congrFun eq z)
  · rintro f ⟨bf,eq⟩
    let t:V→V:=fun x=>invF e.f eb (f x)
    have bm(x:V):e.f (t x)=f x:=finv e.f eb (f x)
    have pf:=(pushIff _ _ bf).mp eq
    refine ⟨t,⟨compBij (invBij eb) bf,?_⟩,funext bm⟩
    intro x y;apply Bool.eq_iff_iff.mpr
    exact (pf x y).trans (by rw [←bm x,←bm y];exact (p _ _).symm)
#print axioms allMaps
#print axioms fiberSize
end A5.FiniteCheck
