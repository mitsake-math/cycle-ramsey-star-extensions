import A5ShapeSignature
namespace A5.FiniteCheck
open Components TCount BridgeTree
variable {A B:Type} [DecidableEq B]
def words (allow:List (A×B)→A→B→Bool):(X:List A)→List B→List (A×B)→List (List B)
  | [],Y,_=>if Y.isEmpty then [[]] else []
  | x::X,Y,P=>(Y.filter (allow P x)).flatMap fun y=>(words allow X (Y.erase y) ((x,y)::P)).map (y::·)
def chain (allow:List (A×B)→A→B→Bool):(P:List (A×B))→List (A×B)→Prop
  | _,[]=>True
  | P,(a,b)::L=>allow P a b=true ∧ chain allow ((a,b)::P) L
theorem wordsND(allow:List (A×B)→A→B→Bool)(X:List A)(Y:List B)(ny:Y.Nodup)(P:List (A×B)):
    (words allow X Y P).Nodup:=by
  induction X generalizing Y P with
  | nil=>cases Y <;> simp [words]
  | cons x X ih=>
    apply List.pairwise_flatMap.mpr;refine ⟨fun y _=>mapDistinct (fun _ _ e=>(List.cons.inj e).2) (ih _ (ny.erase _) _),?_⟩
    apply (ny.filter (allow P x)).imp;intro a b ne v mv w mw eq
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp mv;obtain ⟨w,_,rfl⟩:=List.mem_map.mp mw;exact ne (List.cons.inj eq).1
theorem wordsIff(allow:List (A×B)→A→B→Bool)(X:List A)(Y:List B)(ny:Y.Nodup)(P:List (A×B))(w:List B):
    w∈words allow X Y P ↔ w.Perm Y ∧ X.length=w.length ∧ chain allow P (X.zip w):=by
  induction X generalizing Y P w with
  | nil=>
    cases Y with
    | nil=>cases w <;> simp [words,chain]
    | cons a t=>
      constructor
      · intro m;exact False.elim (List.not_mem_nil m)
      · rintro ⟨p,z,_⟩;have l:=p.length_eq;simp only [List.length_nil,List.length_cons] at z l;omega
  | cons a X ih=>
    constructor
    · intro m;obtain ⟨y,hy,z⟩:=List.mem_flatMap.mp m;obtain ⟨w,mw,rfl⟩:=List.mem_map.mp z
      obtain ⟨yp,ok⟩:=List.mem_filter.mp hy;obtain ⟨p,l,c⟩:=(ih _ (ny.erase y) _ _).mp mw
      have perm:(y::w).Perm Y:=(p.cons y).trans (List.perm_cons_erase yp).symm
      exact ⟨perm,by simp [l],ok,c⟩
    · rintro ⟨pr,le,c⟩;cases w with
      | nil=>simp at le
      | cons y w=>
        have yy:y∈Y:=pr.mem_iff.mp (List.mem_cons_self ..)
        have p:w.Perm (Y.erase y):=List.Perm.cons_inv (pr.trans (List.perm_cons_erase yy))
        exact List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr ⟨yy,c.1⟩,List.mem_map.mpr ⟨w,(ih _ (ny.erase y) _ _).mpr ⟨p,by simpa using le,c.2⟩,rfl⟩⟩
theorem wordsFree (allow:List (A×B)→A→B→Bool)(X:List A)(Y:List B)(ny:Y.Nodup)(len:X.length=Y.length)(P:List (A×B))
    (free:∀P' x y,x∈X→y∈Y→allow P' x y=true):(words allow X Y P).length=fac X.length:=by
  induction X generalizing Y P with
  | nil=>have z:Y=[]:=List.length_eq_zero_iff.mp len.symm;simp [z,words,fac]
  | cons x X ih=>
    have same:Y.filter (allow P x)=Y:=List.filter_eq_self.mpr (fun y ym=>free P x y (List.mem_cons_self ..) ym)
    simp only [words,same,flatLen,List.length_map]
    have cons(y:B)(ym:y∈Y):(words allow X (Y.erase y) ((x,y)::P)).length=fac X.length:=by
      apply ih _ (ny.erase _) (by rw [List.length_erase_of_mem ym,←len];simp) _
      intro p a b am bm;exact free p a b (List.mem_cons_of_mem x am) (List.erase_subset bm)
    have eq:Y.map (fun y=>(words allow X (Y.erase y) ((x,y)::P)).length)=Y.map (fun _=>fac X.length):=List.map_inj_left.mpr cons
    rw [eq,cartConst,←len];rfl
#print axioms wordsND
#print axioms wordsIff
#print axioms wordsFree
end A5.FiniteCheck
