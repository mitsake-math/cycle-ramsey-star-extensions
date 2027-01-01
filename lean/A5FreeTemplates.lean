import A5ColourWords
namespace A5.ColourWords
variable {V:Type} [DecidableEq V]
instance hitDec (a b:V)(e:V×V):Decidable (hit a b e):=by unfold hit Pair;infer_instance
def readHue (a b:V) : List (V×V)→List Hue→Option Hue
| e::l,c::v=>if (a=e.1 && b=e.2)||(a=e.2 && b=e.1) then some c else readHue a b l v
| _,_=>none
theorem readStep (a b:V)(e:V×V)(l:List (V×V))(c:Hue)(v:List Hue):
  readHue a b (e::l) (c::v) = if hit a b e then some c else readHue a b l v:=by
  classical
  by_cases h:hit a b e <;> simp_all [readHue,hit,Pair]
theorem readSymm (a b:V)(l:List (V×V))(v:List Hue):readHue a b l v=readHue b a l v:=by
  induction l generalizing v with
  | nil=>rfl
  | cons e l ih=>cases v with|nil=>rfl|cons c v=>simp only [readStep,hitSymm a b e,ih]
theorem readNone {a b:V}{l:List (V×V)}(out:∀e∈l,¬hit a b e)(c:List Hue):readHue a b l c=none:=by
  induction l generalizing c with
  | nil=>rfl
  | cons e l ih=>
    cases c with
    | nil=>rfl
    | cons x cs=>rw [readStep,if_neg (out e (by simp))];exact ih (fun f m=>out f (by simp [m])) _
theorem readMap {a b:V}(l:List (V×V))(f:V×V→Hue){h:Hue}
    (has:∃e∈l,hit a b e)(all:∀e∈l,hit a b e → f e=h):readHue a b l (l.map f)=some h:=by
  induction l with
  | nil=>simp at has
  | cons e l ih=>
    simp only [List.map_cons,readStep]
    by_cases m:hit a b e
    · simp [m,all e (by simp) m]
    · rw [if_neg m];apply ih
      · obtain ⟨x,mx,hit⟩:=has;exact ⟨x,(List.mem_cons.mp mx).resolve_left (fun eq=>m (eq ▸ hit)),hit⟩
      · exact fun x mx=>all x (by simp [mx])
def Red (x:Option Hue):Prop:= x=some .red ∨ x=some .wild
def Blue (x:Option Hue):Prop:=x=some .blue ∨ x=some .wild
noncomputable def tint (r b:Prop):Hue:=by classical exact if r then if b then .wild else .red else .blue
noncomputable def encode (l:List (V×V))(R B:Graph V):List Hue:=l.map (fun e=>tint (R e.1 e.2) (B e.1 e.2))
def fromRed (l:List (V×V))(c:List Hue):Graph V:=fun a b=>Red (readHue a b l c)
def fromBlue (l:List (V×V))(c:List Hue):Graph V:=fun a b=>Blue (readHue a b l c)
def fromWild (l:List (V×V))(c:List Hue):Graph V:=fun a b=>readHue a b l c=some .wild
theorem tintSelf (c:Hue):tint (Red (some c)) (Blue (some c))=c:=by cases c <;> simp [tint,Red,Blue]
omit [DecidableEq V] in
theorem hitTranspose (e f:V×V):hit e.1 e.2 f ↔ hit f.1 f.2 e:=by
  unfold hit Pair;constructor <;> rintro (⟨x,y⟩|⟨x,y⟩) <;> first | exact .inl ⟨x.symm,y.symm⟩ | exact .inr ⟨y.symm,x.symm⟩
theorem encodeOfCode {l:List (V×V)}(nd:l.Pairwise (fun e f=>¬hit e.1 e.2 f)){c:List Hue}(len:c.length=l.length):
    encode l (fromRed l c) (fromBlue l c)=c:=by
  induction l generalizing c with
  | nil=>have e:=List.length_eq_zero_iff.mp len;subst c;rfl
  | cons e l ih=>
    cases c with
    | nil=>simp at len
    | cons x c=>
      have ⟨ne,pr⟩:=List.pairwise_cons.mp nd
      have h(t:V×V)(m:t∈l):¬hit t.1 t.2 e:=fun f=>ne t m ((hitTranspose _ _).mpr f)
      have self:hit e.1 e.2 e:=.inl ⟨rfl,rfl⟩
      have eq:encode l (fromRed (e::l) (x::c)) (fromBlue (e::l) (x::c))=encode l (fromRed l c) (fromBlue l c):=by
        apply List.map_inj_left.mpr;intro t m;simp [fromRed,fromBlue,readStep,h t m]
      change tint _ _ :: encode l _ _ = x::c
      have first:tint (fromRed (e::l) (x::c) e.1 e.2) (fromBlue (e::l) (x::c) e.1 e.2)=x:=by simp [fromRed,fromBlue,readStep,self,tintSelf]
      rw [first,eq,ih pr (by simpa using len)]
theorem readTotal {l:List (V×V)}{c:List Hue}(len:c.length=l.length){a b:V}(has:∃e∈l,hit a b e):
    ∃h,readHue a b l c=some h:=by
  induction l generalizing c with
  | nil=>simp at has
  | cons e l ih=>
    cases c with
    | nil=>simp at len
    | cons x c=>
      by_cases m:hit a b e
      · exact ⟨x,by simp [readStep,m]⟩
      · obtain ⟨t,mem,z⟩:=has
        have mt: t∈l:=(List.mem_cons.mp mem).resolve_left (fun eq=>m (eq ▸ z))
        simpa only [readStep,if_neg m] using ih (by simpa using len : c.length=l.length) ⟨t,mt,z⟩
theorem isTemplate (H:Host V) {c:List Hue}(m:c∈words (edges H.all).length):
    Old (fromWild (edges H.all) c) (fromRed (edges H.all) c) (fromBlue (edges H.all) c):=by
  have n:∀a,readHue a a (edges H.all) c=none:=by
    intro a;apply readNone;intro e me h
    rcases h with ⟨x,y⟩|⟨y,x⟩ <;> exact keyNe H.nd me (x.symm.trans y)
  refine ⟨⟨fun a=>by simp [fromRed,Red,n],fun a b h=>by simpa only [fromRed,←readSymm a b] using h⟩,
          ⟨fun a=>by simp [fromBlue,Blue,n],fun a b h=>by simpa only [fromBlue,←readSymm a b] using h⟩,?_,?_⟩
  · intro a b ne;obtain ⟨x,eq⟩:=readTotal ((memWords ..).mp m) (keyCovers (H.full a) (H.full b) ne)
    cases x <;> simp [fromRed,fromBlue,Red,Blue,eq]
  · intro a b;unfold fromRed fromBlue fromWild Red Blue;cases v:readHue a b (edges H.all) c with|none=>simp|some z=>cases z <;> simp
omit [DecidableEq V] in
theorem labelInvariant {R:Graph V}(s:Simple R){a b:V}{e:V×V}(h:hit a b e):R e.1 e.2 ↔ R a b:=by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact ⟨s.2 _ _,s.2 _ _⟩
theorem templateToWords (H:Host V) {F R B:Graph V}(o:Old F R B):
    ∃c,(c∈words (edges H.all).length ∧ fromRed (edges H.all) c=R ∧ fromBlue (edges H.all) c=B) ∧
       ∀z,(z∈words (edges H.all).length ∧ fromRed (edges H.all) z=R ∧ fromBlue (edges H.all) z=B) → z=c:=by
  classical
  let L:=edges H.all
  let c:=encode L R B
  have cm:c∈words L.length:=(memWords ..).mpr (List.length_map ..)
  have val(a b:V)(ne:a≠b):readHue a b L c=some (tint (R a b) (B a b)):=by
    apply readMap _ _ (keyCovers (H.full a) (H.full b) ne)
    intro e _ h;rw [labelInvariant o.1 h,labelInvariant o.2.1 h]
  have rx:fromRed L c=R:=by
    funext a b;apply propext;by_cases ne:a=b
    · subst b;exact iff_of_false ((isTemplate H cm).1.1 a) (o.1.1 a)
    · have cover:=o.2.2.1 a b ne;rw [fromRed,val a b ne];unfold Red tint;by_cases ar:R a b <;> by_cases ab:B a b <;> simp_all
  have bx:fromBlue L c=B:=by
    funext a b;apply propext;by_cases ne:a=b
    · subst b;exact iff_of_false ((isTemplate H cm).2.1.1 a) (o.2.1.1 a)
    · have cover:=o.2.2.1 a b ne;rw [fromBlue,val a b ne];unfold Blue tint;by_cases ar:R a b <;> by_cases ab:B a b <;> simp_all
  refine ⟨c,⟨cm,rx,bx⟩,?_⟩
  rintro z ⟨zm,rz,bz⟩;have e:=encodeOfCode (keys H.nd) ((memWords ..).mp zm);rw [rz,bz] at e;exact e.symm
end A5.ColourWords
