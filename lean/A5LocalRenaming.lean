import A5PrescriptionTiers
namespace A5.Components
variable {V W:Type}
structure Naming (u:List V)(v:List W) where
  f:V→W
  g:W→V
  fmem:∀x,x∈u→f x∈v
  gmem:∀x,x∈v→g x∈u
  gf:∀x,x∈u→g (f x)=x
  fg:∀x,x∈v→f (g x)=x
namespace Naming
variable {u:List V}{v:List W}
def inv(e:Naming u v):Naming v u:=⟨e.g,e.f,e.gmem,e.fmem,e.fg,e.gf⟩
def moved(e:Naming u v)(G:Graph V):Graph W:=fun x y=>x∈v ∧ y∈v ∧ G (e.g x) (e.g y)
theorem fInject(e:Naming u v){x y:V}(mx:x∈u)(my:y∈u)(h:e.f x=e.f y):x=y:=(e.gf x mx).symm.trans ((congrArg e.g h).trans (e.gf y my))
theorem forward(e:Naming u v){G:Graph V}(sup:Supported G u){x y:V}(h:G x y):e.moved G (e.f x) (e.f y):=by
  obtain ⟨a,b⟩:=sup x y h;exact ⟨e.fmem x a,e.fmem y b,by simpa only [e.gf x a,e.gf y b] using h⟩
theorem roundtrip(e:Naming u v){G:Graph V}(sup:Supported G u):e.inv.moved (e.moved G)=G:=by
  funext x y;apply propext;constructor
  · rintro ⟨a,b,_,_,hit⟩;simpa only [inv,e.gf x a,e.gf y b] using hit
  · intro h;exact ⟨(sup x y h).1,(sup x y h).2,e.forward sup h⟩
theorem msimple(e:Naming u v){G:Graph V}(sg:Simple G):Simple (e.moved G):=⟨fun _ h=>sg.1 _ h.2.2,fun _ _ h=>⟨h.2.1,h.1,sg.2 _ _ h.2.2⟩⟩
theorem msupp(e:Naming u v)(G:Graph V):Supported (e.moved G) v:=fun _ _ h=>⟨h.1,h.2.1⟩
theorem walkChange{G:Graph V}{D:Graph W}(f:V→W)(map:∀a b,G a b→D (f a) (f b)){x y:V}(h:Walk G x y):Walk D (f x) (f y):=by
  induction h with|refl=>exact .refl|step _ e ih=>exact .step ih (map _ _ e)
theorem mconn(e:Naming u v){G:Graph V}(sg:Simple G)(sup:Supported G u)(co:ConnectedOn G u):ConnectedOn (e.moved G) v:=by
  classical
  apply (connectedIff (e.msimple sg) _).mpr;intro x y a b
  have q:Walk G (e.g x) (e.g y):=(connectedIff sg _).mp co _ _ (e.gmem _ a) (e.gmem _ b)
  have w:=walkChange e.f (fun _ _=>e.forward sup) q;simpa only [e.fg _ a,e.fg _ b] using w
theorem bridgePull(e:Naming u v){G:Graph V}(sg:Simple G)(sup:Supported G u)(j:HasBridge (e.moved G)):HasBridge G:=by
  classical
  obtain ⟨a,b,h⟩:=j;obtain ⟨edge,no⟩:=(bridgeIff (e.msimple sg) a b).mp h
  refine ⟨e.g a,e.g b,(bridgeIff sg _ _).mpr ⟨edge.2.2,?_⟩⟩;intro path;apply no
  have tr(x y:V)(h:dropEdge G (e.g a) (e.g b) x y):dropEdge (e.moved G) a b (e.f x) (e.f y):=by
    obtain ⟨mx,my⟩:=sup x y h.1
    refine ⟨e.forward sup h.1,fun hit=>h.2 ?_⟩
    rcases hit with ⟨s,t⟩|⟨s,t⟩
    · exact .inl ⟨(e.gf x mx).symm.trans (congrArg e.g s),(e.gf y my).symm.trans (congrArg e.g t)⟩
    · exact .inr ⟨(e.gf x mx).symm.trans (congrArg e.g s),(e.gf y my).symm.trans (congrArg e.g t)⟩
  simpa only [e.fg a edge.1,e.fg b edge.2.1] using walkChange e.f tr path
end Naming
end A5.Components
