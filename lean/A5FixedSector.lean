import A5Inaccessible
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
def cart {A B:Type}(x:List A)(y:List B):List (A×B):=x.flatMap (fun a=>y.map (a,·))
theorem cartMem {A B:Type}{x:List A}{y:List B}{p:A×B}:p∈cart x y ↔ p.1∈x ∧ p.2∈y:=by
  constructor
  · intro h;obtain ⟨a,ma,c⟩:=List.mem_flatMap.mp h;obtain ⟨b,mb,rfl⟩:=List.mem_map.mp c;exact ⟨ma,mb⟩
  · rintro ⟨a,b⟩;exact List.mem_flatMap.mpr ⟨p.1,a,List.mem_map.mpr ⟨p.2,b,rfl⟩⟩
theorem cartND {A B:Type}{x:List A}{y:List B}(nx:x.Nodup)(ny:y.Nodup):(cart x y).Nodup:=by
  refine List.pairwise_flatMap.mpr ⟨fun a _=>mapDistinct (fun _ _ e=>congrArg Prod.snd e) ny,?_⟩
  apply nx.imp;intro a b ne x mx y my e;obtain ⟨_,_,rfl⟩:=List.mem_map.mp mx;obtain ⟨_,_,rfl⟩:=List.mem_map.mp my;exact ne (congrArg Prod.fst e)
theorem cartCat (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
theorem cartFlat {A B:Type}(L:List A)(f:A→List B)(v:B→Nat):((L.flatMap f).map v).sum=(L.map (fun x=>((f x).map v).sum)).sum:=by
  induction L with|nil=>rfl|cons a l ih=>simp [cartCat,ih]
theorem cartMul {A:Type}(L:List A)(f:A→Nat)(c:Nat): (L.map (fun x=>c*f x)).sum=c*(L.map f).sum:=by
  induction L with|nil=>simp|cons a l ih=>simp [ih,Nat.mul_add]
theorem cartConst {A:Type}(L:List A)(c:Nat):(L.map (fun _=>c)).sum=L.length*c:=by
  induction L with|nil=>simp|cons a l ih=>simp [ih,Nat.add_mul,Nat.add_comm]
theorem cartWeight {A B:Type}(x:List A)(y:List B)(f:A→Nat)(g:B→Nat):((cart x y).map (fun z=>f z.1*g z.2)).sum=(x.map f).sum*(y.map g).sum:=by
  unfold cart;rw [cartFlat];simp only [List.map_map,Function.comp_def,cartMul];simpa only [Nat.mul_comm] using cartMul x f (y.map g).sum
abbrev Fixed (r u:List V):=Tmpl r × Decor r u
noncomputable def fixedWeight {r u:List V}(w:Nat)(p:Fixed r u):Nat:=wt w p.1*decoWt w p.2
def allowed {r u:List V}(p:Fixed r u):Prop:=edgeCount p.1.blue r≤1 ∨ ∃z,z∈r ∧ twoBlue p.1 z ∧ absent p.2 z
noncomputable def extra {r u:List V}(nr:r.Nodup)(nu:u.Nodup)(z:{v // v∈r}):List (Fixed r u):=
  cart (pointed nr z) ((allT u nu).map (starDecor z))
noncomputable def fixedAll {r u:List V}(nr:r.Nodup)(nu:u.Nodup):List (Fixed r u):=
  cart (cores r nr) (enumD r u nu)++r.attach.flatMap (extra nr nu)
theorem extraIff {r u:List V}(nr:r.Nodup)(nu:u.Nodup)(z:{v // v∈r})(p:Fixed r u):
    p∈extra nr nu z ↔ twoBlue p.1 z.val ∧ absent p.2 z.val:=by rw [extra,cartMem,pointedIff,starListIff]
theorem fixedIff {r u:List V}(nr:r.Nodup)(nu:u.Nodup)(p:Fixed r u): p∈fixedAll nr nu ↔ allowed p:=by
  unfold fixedAll allowed;rw [List.mem_append,cartMem,coresIff]
  constructor
  · rintro (⟨c,_⟩|m);exact .inl c;obtain ⟨z,_,h⟩:=List.mem_flatMap.mp m;exact .inr ⟨z.val,z.property,(extraIff nr nu z p).mp h⟩
  · rintro (c|⟨z,m,h,g⟩);exact .inl ⟨c,enumDmem ..⟩;exact .inr (List.mem_flatMap.mpr ⟨⟨z,m⟩,List.mem_attach ..,(extraIff nr nu _ _).mpr ⟨h,g⟩⟩)
theorem fixedND {r u:List V}(nr:r.Nodup)(nu:u.Nodup)(x:V)(mx:x∈u):(fixedAll nr nu).Nodup:=by
  have ex (z:{v // v∈r}):(extra nr nu z).Nodup:=cartND (pointedND nr z) (starListND z nu)
  have exs:(r.attach.flatMap (extra nr nu)).Nodup:=by
    refine List.pairwise_flatMap.mpr ⟨fun z _=>ex z,?_⟩
    have e:List.Pairwise (fun a b:{v // v∈r}=>a.val≠b.val) r.attach:=List.pairwise_map.mp (by simpa using nr:(r.attach.map Subtype.val).Nodup)
    apply e.imp;intro a b ne p mp q mq eq;subst q;exact ne (absentUnique x mx ((extraIff nr nu a p).mp mp).2 ((extraIff nr nu b p).mp mq).2)
  refine List.pairwise_append.mpr ⟨cartND (coresND nr) (enumDnd nr u nu),exs,?_⟩
  intro p mp q mq eq;subst q;have lo:=(coresIff nr p.1).mp (cartMem.mp mp).1
  obtain ⟨z,_,h⟩:=List.mem_flatMap.mp mq;have hi:=twoBlueSize z.property ((extraIff nr nu z p).mp h).1;omega
theorem fixedSum {r u:List V}(nr:r.Nodup)(nu:u.Nodup)(w:Nat):
    ((fixedAll nr nu).map (fixedWeight w)).sum=
    (1+(1+w)*pairsN r.length)*decoratedScalar r.length w u.length+
    r.length*(((1+w)*(r.length-1))*((1+w)*pairsN (r.length-1))*free u.length w):=by
  have base:((cart (cores r nr) (enumD r u nu)).map (fixedWeight w)).sum=(1+(1+w)*pairsN r.length)*decoratedScalar r.length w u.length:=by
    rw [show fixedWeight (r:=r) (u:=u) w=(fun p=>wt w p.1*decoWt w p.2) from rfl,cartWeight,coresSum,decorScalarCorrect nr w _ _ nu rfl]
  have over(z:{v // v∈r}):((extra nr nu z).map (fixedWeight w)).sum=((1+w)*(r.length-1))*((1+w)*pairsN (r.length-1))*free u.length w:=by
    unfold extra;rw [show fixedWeight (r:=r) (u:=u) w=(fun p=>wt w p.1*decoWt w p.2) from rfl,cartWeight,pointedSum,starListSum]
  unfold fixedAll;rw [List.map_append,cartCat,base,cartFlat];simp only [over,cartConst,List.length_attach]
#print axioms fixedIff
#print axioms fixedND
#print axioms fixedSum
end A5.Components
