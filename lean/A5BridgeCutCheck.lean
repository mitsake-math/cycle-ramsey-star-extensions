import A5EnumerateEdges
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
def crossed (p:V→Bool)(E:List (V×V)):List (V×V):=E.filter (fun e=>p e.1!=p e.2)
omit [DecidableEq V] in
theorem crossMem (p:V→Bool)(E:List (V×V))(e:V×V):e∈crossed p E ↔ e∈E ∧ p e.1≠p e.2:=by simp [crossed]
theorem twoDistinct {A:Type}{s:List A}(n:s.Nodup):2≤s.length ↔ ∃a∈s,∃b∈s,a≠b:=by
  cases s with
  | nil=>simp
  | cons a l=>cases l with
    | nil=>simp
    | cons b s=>refine ⟨fun _=>⟨a,by simp,b,by simp,fun e=>(List.nodup_cons.mp n).1 (by simp [e])⟩,fun _=>by simp⟩
omit [DecidableEq V] in
theorem hitCommon{e f:V×V}{a b:V}(x:Pair a b e.1 e.2)(y:Pair a b f.1 f.2):hit e.1 e.2 f:=by
  unfold hit Pair at *;rcases x with ⟨x1,x2⟩|⟨x1,x2⟩ <;> rcases y with ⟨y1,y2⟩|⟨y1,y2⟩ <;> simp_all
omit [DecidableEq V] in
theorem cutTwo {u:List V}{E:List (V×V)}(nd:u.Nodup)(m:E∈powers (edges u))(p:V→Bool){i j:V}(mi:i∈u)(mj:j∈u):
    (∀a b,a∈u→b∈u→∃x y,fromPairs E x y ∧ p x≠p y ∧ ¬Pair a b x y) ↔ 2≤(crossed p E).length:=by
  let sub:= (powerSub m).subset
  have n: E.Nodup:=(powerSub m).nodup (allKeysND nd)
  have nc:(crossed p E).Nodup:=n.filter _;rw [twoDistinct nc]
  constructor
  · intro hc
    have find(a b:V)(ma:a∈u)(mb:b∈u):∃e∈crossed p E,¬Pair a b e.1 e.2:=by
      obtain ⟨x,y,⟨e,me,h⟩,sep,no⟩:=hc a b ma mb
      refine ⟨e,(crossMem ..).mpr ⟨me,?_⟩,?_⟩
      · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact sep;exact Ne.symm sep
      · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact no;exact fun v=>no ((hitSymm e.1 e.2 (a,b)).mp v)
    obtain ⟨e,me,_⟩:=find i j mi mj
    have q:=keyMem (sub ((crossMem ..).mp me).1)
    obtain ⟨f,mf,ne⟩:=find e.1 e.2 q.1 q.2
    exact ⟨e,me,f,mf,fun z=>ne (z ▸ (show Pair e.1 e.2 e.1 e.2 from .inl ⟨rfl,rfl⟩))⟩
  · rintro ⟨e,me,f,mf,ne⟩ a b _ _
    have ce:=(crossMem ..).mp me;have cf:=(crossMem ..).mp mf
    have get(h:V×V)(m:h∈E)(d:p h.1≠p h.2)(no:¬Pair a b h.1 h.2):∃x y,fromPairs E x y ∧ p x≠p y ∧ ¬Pair a b x y:=⟨h.1,h.2,⟨h,m,.inl ⟨rfl,rfl⟩⟩,d,no⟩
    by_cases he:Pair a b e.1 e.2
    · exact get f cf.1 cf.2 (fun hf=>ne (sameKey nd (sub ce.1) (sub cf.1) (hitCommon he hf)))
    · exact get e ce.1 ce.2 he
def subsetPass(u:List V)(E:List (V×V))(S:List V):Bool:=
  let p:=fun x=>decide (x∈S)
  !(u.any p && u.any (fun x=> !(p x))) || decide (2≤(crossed p E).length)
def testB(u:List V)(E:List (V×V)):Bool:=(powers u).all (subsetPass u E)
theorem properPass{u:List V}{E:List (V×V)}(S:List V):subsetPass u E S=true ↔
    (∀i j,i∈u→j∈u→i∈S→j∉S→2≤(crossed (fun x=>decide (x∈S)) E).length):=by
  simp [subsetPass]
  constructor
  · intro h x y mx my hx hy
    rcases h with (none|all)|good
    · exact False.elim (none _ mx hx)
    · exact False.elim (hy (all _ my))
    · exact good
  · intro h
    by_cases l:∃x∈u,x∈S
    · by_cases r:∃y∈u,y∉S
      · obtain ⟨a,ma,ha⟩:=l;obtain ⟨b,mb,hb⟩:=r;exact .inr (h a b ma mb ha hb)
      · exact .inl (.inr (fun y my=>Classical.byContradiction (fun hy=>r ⟨y,my,hy⟩)))
    · exact .inl (.inl (fun x mx hx=>l ⟨x,mx,hx⟩))
end A5.Components
