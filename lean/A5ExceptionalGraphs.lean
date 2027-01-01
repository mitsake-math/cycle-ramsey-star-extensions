import A5BooleanGraphWord
import A5LocalWords
namespace A5.Interval.Seven
open ColourWords Components
def labelND:labels.Nodup:=(finiteHost 7).nd
def labelMem(x:V7):x∈labels:=(finiteHost 7).full x
abbrev T7:=Tmpl labels
def allowed(t:T7):Prop:=Safe t.wild t.red t.blue 6 6
theorem allowIff(t:T7):allowed t ↔ ¬Nonempty (Cycle t.red 6) ∧ ¬Nonempty (Cycle t.blue 6):=by
  constructor
  · intro h;exact h.2.2.2.2
  · intro h;exact ⟨t.sr,t.sb,fun x y=>t.covers x y (labelMem _) (labelMem _),fun _ _=>Iff.rfl,h⟩
noncomputable def allSafe7:List T7:=by classical exact (allT labels labelND).filter (fun t=>decide (allowed t))
theorem allSafe7Iff(t:T7):t∈allSafe7 ↔ allowed t:=by classical simp [allSafe7,allMem labelND t]
theorem allSafe7ND:allSafe7.Nodup:=by classical exact (allND labelND).filter _
private theorem takeWeighted {A:Type}(f:A→Bool)(g:A→Nat)(l:List A):
    ((l.filter f).map g).sum=(l.map (fun x=>if f x then g x else 0)).sum:=by
  induction l with|nil=>rfl|cons a l h=>cases e:f a <;> simp [e,h]
theorem actualInterval
    (binary:∀c:List Bool,c.length=21→(accepts step 21 1 c=true ↔ ordinaryOK pairs c))(w:Nat):
    (allSafe7.map (Components.wt w)).sum=interval step w 21 1 1:=by
  classical
  have pl:pairs.length=21:=by decide
  let f:T7→Bool:=fun t=>decide (allowed t)
  rw [allSafe7,takeWeighted,←sumIntervals]
  change ((allT labels labelND).map (fun t=>if f t then Components.wt w t else 0)).sum=_
  unfold allT;rw [List.map_map]
  have same (c:{c // c∈words pairs.length}):
      (if f (decode labelND c.property) then Components.wt w (decode labelND c.property) else 0)=term step w 21 1 1 c.val:=by
    have len:c.val.length=21:=((memWords ..).mp c.property).trans pl
    have lc:(c.val.map low).length=21:=by simpa using len
    have hc:(c.val.map high).length=21:=by simpa using len
    have ok:allowed (decode labelND c.property) ↔ accepts step 21 1 (c.val.map low)=true ∧ accepts step 21 1 (c.val.map high)=true:=by
      rw [allowIff,binary _ lc,binary _ hc];exact endpointsSafe pairs c.val
    have wt:=weighCode labelND (decode labelND c.property) w;rw [writeDecode] at wt
    simp only [term,Bool.and_eq_true, f,decide_eq_true_eq,ok,wt]
  have lEq:((words pairs.length).attach.map (fun c=>if f (decode labelND c.property) then Components.wt w (decode labelND c.property) else 0))=
      ((words pairs.length).attach.map (fun c=>term step w 21 1 1 c.val)):=List.map_inj_left.mpr (fun c _=>same c)
  change (List.map _ (words pairs.length).attach).sum=_
  exact (congrArg List.sum lEq).trans (by simp [pl])
#print axioms allSafe7Iff
#print axioms allSafe7ND
#print axioms actualInterval
end A5.Interval.Seven
