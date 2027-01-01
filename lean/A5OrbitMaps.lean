import A5OrbitWords
namespace A5.FiniteCheck
open Components Equality BridgeTree
variable {V:Type} [DecidableEq V]
def decode:List V→List V→V→V
  | a::X,b::w,x=>if x=a then b else decode X w x
  | _,_,x=>x
theorem decodeMap(f:V→V)(X:List V){x:V}(m:x∈X):decode X (X.map f) x=f x:=by
  induction X with
  | nil=>contradiction
  | cons a X ih=>
    by_cases eq:x=a
    · simp [decode,eq]
    · simp [decode,eq,ih ((List.mem_cons.mp m).resolve_left eq)]
theorem decodeWord(X w:List V)(nx:X.Nodup)(le:w.length=X.length):X.map (decode X w)=w:=by
  induction X generalizing w with
  | nil=>have e:w=[]:=List.length_eq_zero_iff.mp le;simp [e]
  | cons a X ih=>
    cases w with
    | nil=>simp at le
    | cons b w=>
      have q:=List.nodup_cons.mp nx
      have eq:X.map (decode (a::X) (b::w))=X.map (decode X w):=by
        apply List.map_inj_left.mpr;intro x m;have n:x≠a:=fun e=>q.1 (e ▸ m);simp [decode,n]
      simp only [List.map_cons,decode,↓reduceIte];change b::X.map (decode (a::X) (b::w))=b::w
      rw [eq,ih w q.2 (by simpa using le)]
def Bijective {V:Type}(f:V→V):Prop:=(∀x y,f x=f y→x=y) ∧ ∀x,∃y,f y=x
theorem permIsBij(H:Host V)(X:List V)(hx:X.Perm H.all)(f:V→V):
    (X.map f).Perm H.all ↔ Bijective f:=by
  have xm(x:V):x∈X:=hx.mem_iff.mpr (H.full _)
  constructor
  · intro p
    have nd:(X.map f).Nodup:=p.nodup_iff.mpr H.nd
    have sep:List.Pairwise (fun a b=>f a≠f b) X:=List.pairwise_map.mp nd
    constructor
    · intro x y eq;by_cases same:x=y
      · exact same
      obtain ⟨i,hi,ei⟩:=List.getElem_of_mem (xm x);obtain ⟨j,hj,ej⟩:=List.getElem_of_mem (xm y)
      by_cases lt:i<j
      · have ne:=List.pairwise_iff_getElem.mp sep i j hi hj lt;exact False.elim (ne (ei ▸ ej ▸ eq))
      · by_cases gt:j<i
        · have ne:=List.pairwise_iff_getElem.mp sep j i hj hi gt;exact False.elim (ne (ej ▸ ei ▸ eq.symm))
        · have e:i=j:=by omega
          subst j;exact ei.symm.trans ej
    · intro x;have m:=p.mem_iff.mpr (H.full x);obtain ⟨y,_,e⟩:=List.mem_map.mp m;exact ⟨y,e⟩
  · intro b;exact (hx.map f).trans (hostPerm H H ⟨f,b.1,b.2⟩)
theorem countMaps(H:Host V)(X:List V)(hx:X.Perm H.all)(allow:List (V×V)→V→V→Bool)(P:(V→V)→Prop)
    (spec:∀f,Bijective f→(chain allow [] (X.zip (X.map f)) ↔ P f)):
    Counted (fun f=>Bijective f ∧ P f) (words allow X H.all []).length:=by
  let L:=words allow X H.all []
  have nx:=hx.nodup_iff.mpr H.nd
  apply countedMap (countedList (wordsND allow X _ H.nd [])) (decode X)
  · intro w m;obtain ⟨perm,le,ch⟩:=(wordsIff allow X H.all H.nd [] w).mp m
    have inv:=decodeWord X w nx le.symm
    have bij:=(permIsBij H X hx (decode X w)).mp (by rwa [inv])
    exact ⟨bij,(spec _ bij).mp (by rwa [inv])⟩
  · intro v w vm wm eq
    obtain ⟨_,vl,_⟩:=(wordsIff allow X H.all H.nd [] v).mp vm
    obtain ⟨_,wl,_⟩:=(wordsIff allow X H.all H.nd [] w).mp wm
    exact (decodeWord X v nx vl.symm).symm.trans ((congrArg (fun f=>X.map f) eq).trans (decodeWord X w nx wl.symm))
  · rintro f ⟨bij,p⟩
    exact ⟨X.map f,(wordsIff allow X H.all H.nd [] _).mpr ⟨(permIsBij H X hx f).mpr bij,by simp,(spec _ bij).mpr p⟩,
      funext (fun x=>decodeMap f X (hx.mem_iff.mpr (H.full x)))⟩
#print axioms countMaps
end A5.FiniteCheck
