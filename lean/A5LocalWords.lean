import A5RedBijection
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
theorem noKey {u:List V}{a b:V}(nd:u.Nodup)(h:¬(a∈u ∧ b∈u ∧ a≠b))(c:List Hue):readHue a b (edges u) c=none:=by
  apply readNone;intro e m hit
  obtain ⟨s,t⟩:=keyMem m;have diff:=keyNe nd m
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact h ⟨s,t,diff⟩;exact h ⟨t,s,Ne.symm diff⟩
def decode {u:List V}(nd:u.Nodup){c:List Hue}(hc:c∈words (edges u).length):Tmpl u where
  red:=fromRed (edges u) c
  blue:=fromBlue (edges u) c
  sr:=⟨fun a h=>by simp [fromRed,Red,noKey nd (a:=a) (b:=a) (by simp) c] at h,fun x y h=>by simpa only [fromRed,←readSymm x y] using h⟩
  sb:=⟨fun a h=>by simp [fromBlue,Blue,noKey nd (a:=a) (b:=a) (by simp) c] at h,fun x y h=>by simpa only [fromBlue,←readSymm x y] using h⟩
  lr x y h:=by apply Classical.byContradiction;intro n;have v:=noKey nd (a:=x) (b:=y) (fun z=>n ⟨z.1,z.2.1⟩) c;simp [fromRed,Red,v] at h
  lb x y h:=by apply Classical.byContradiction;intro n;have v:=noKey nd (a:=x) (b:=y) (fun z=>n ⟨z.1,z.2.1⟩) c;simp [fromBlue,Blue,v] at h
  covers x y mx my ne:=by obtain ⟨v,eq⟩:=readTotal ((memWords ..).mp hc) (keyCovers mx my ne);cases v <;> simp [fromRed,fromBlue,Red,Blue,eq]
noncomputable def writeCode {u:List V}(t:Tmpl u):List Hue:=encode (edges u) t.red t.blue
omit [DecidableEq V] in
theorem written {u:List V}(t:Tmpl u):writeCode t∈words (edges u).length:=(memWords ..).mpr (List.length_map ..)
theorem decodeWrite {u:List V}(nd:u.Nodup)(t:Tmpl u):decode nd (written t)=t:=by
  classical
  let c:=writeCode t
  have val(a b:V)(key:a∈u ∧ b∈u ∧ a≠b):readHue a b (edges u) c=some (tint (t.red a b) (t.blue a b)):=by
    apply readMap _ _ (keyCovers key.1 key.2.1 key.2.2);intro e _ h;rw [labelInvariant t.sr h,labelInvariant t.sb h]
  have noneR(a b:V)(no:¬(a∈u ∧ b∈u ∧ a≠b)):¬t.red a b:=fun h=>no ⟨(t.lr _ _ h).1,(t.lr _ _ h).2,fun eq=>t.sr.1 _ (eq ▸ h)⟩
  have noneB(a b:V)(no:¬(a∈u ∧ b∈u ∧ a≠b)):¬t.blue a b:=fun h=>no ⟨(t.lb _ _ h).1,(t.lb _ _ h).2,fun eq=>t.sb.1 _ (eq ▸ h)⟩
  apply Tmpl.ext <;> funext a b <;> apply propext
  · change Red (readHue a b (edges u) c) ↔ t.red a b
    by_cases key:a∈u ∧ b∈u ∧ a≠b
    · rw [val a b key];have h:=t.covers _ _ key.1 key.2.1 key.2.2
      by_cases y:t.red a b <;> by_cases z:t.blue a b <;> simp_all [Red,tint]
    · simp [noKey nd key c,Red,noneR _ _ key]
  · change Blue (readHue a b (edges u) c) ↔ t.blue a b
    by_cases key:a∈u ∧ b∈u ∧ a≠b
    · rw [val a b key];have h:=t.covers _ _ key.1 key.2.1 key.2.2
      by_cases y:t.red a b <;> by_cases z:t.blue a b <;> simp_all [Blue,tint]
    · simp [noKey nd key c,Blue,noneB _ _ key]
theorem writeDecode {u:List V}(nd:u.Nodup){c:List Hue}(hc:c∈words (edges u).length):writeCode (decode nd hc)=c:=
  encodeOfCode (keys nd) ((memWords ..).mp hc)
noncomputable def allT (u:List V)(nd:u.Nodup):List (Tmpl u):=
  (words (edges u).length).attach.map (fun c=>decode nd c.property)
theorem allMem {u:List V}(nd:u.Nodup)(t:Tmpl u):t∈allT u nd:=
  List.mem_map.mpr ⟨⟨writeCode t,written t⟩,List.mem_attach _ _,decodeWrite nd t⟩
theorem allND {u:List V}(nd:u.Nodup):(allT u nd).Nodup:=by
  apply mapDistinct
  · intro x y h;apply Subtype.ext
    have eq:=congrArg writeCode h;exact (writeDecode nd x.property).symm.trans (eq.trans (writeDecode nd y.property))
  · have n: List.Pairwise (fun x y : {c // c∈words (edges u).length} => x.val≠y.val) (words (edges u).length).attach := List.pairwise_map.mp (by simpa using wordsND (edges u).length : ((words (edges u).length).attach.map Subtype.val).Nodup)
    exact n.imp (fun ne eq=>ne (congrArg Subtype.val eq))
omit [DecidableEq V] in
theorem weighCode {u:List V}(_nd:u.Nodup)(t:Tmpl u)(w:Nat):weight w (writeCode t)=wt w t:=by
  have e:=filterEncode (edges u) t.wild t.red t.blue (fun _ _=>Iff.rfl)
  rw [countEdgeKeys] at e;exact congrArg (fun n=>w^n) e
theorem allWeight {u:List V}(nd:u.Nodup)(w:Nat):((allT u nd).map (wt w)).sum=(2+w)^(pairsN u.length):=by
  have eq:((allT u nd).map (wt w))=(words (edges u).length).map (weight w):=by
    unfold allT;rw [List.map_map]
    have same:((words (edges u).length).attach.map (fun c=>wt w (decode nd c.property)))=
        ((words (edges u).length).attach.map (fun c=>weight w c.val)):=by
      apply List.map_inj_left.mpr;intro c _;have q:=weighCode nd (decode nd c.property) w
      rw [writeDecode] at q;exact q.symm
    change (List.map _ (words (edges u).length).attach)=_
    exact same.trans (by simp)
  rw [eq,wordsWeight,edgeLength]
#print axioms allMem
#print axioms allND
#print axioms allWeight
end A5.Components
