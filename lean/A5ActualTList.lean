import A5SExactWeight
import A5GlobalT
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
structure TFrame(H:Host V)(k:Nat) where
  anchor:V
  tail:List V
  ord:H.all=anchor::tail
  len:tail.length=(2*k-2)+(2*k-2)+1
  hk:2≤k
variable {H:Host V}{k:Nat}
def TFrame.keys (p:TFrame H k):List (List V×Option (Mark V)):=Codes H.all p.anchor p.tail (2*k-2)
def TFrame.claim (_p:TFrame H k)(c:List V×Option (Mark V))(t:Tmpl H.all):Prop:=
    Nonempty (TShape t.red t.blue k) ∧ represents H.all k c.1 c.2 t.red t.blue ∧
    t.wild=isWild c.2 ∧ ∀s:Tmpl H.all,represents H.all k c.1 c.2 s.red s.blue→s=t
theorem TFrame.existsReal (p:TFrame H k)(q:{c // c∈p.keys}):∃t:Tmpl H.all,p.claim q.val t:=by
  obtain ⟨R,B,sf,shape,rep,uniq⟩:=keyTemplate H (n:=3) (Nat.le_trans (by decide) p.hk) (by decide) p.ord p.len q.property
  let t:Tmpl H.all:=⟨R,B,sf.1,sf.2.1,fun x y _=>⟨H.full x,H.full y⟩,fun x y _=>⟨H.full x,H.full y⟩,fun x y _ _=>sf.2.2.1 x y⟩
  refine ⟨t,shape,rep,?_,?_⟩
  · exact funext (fun x=>funext (fun y=>propext (sf.2.2.2.1 x y).symm))
  · intro v h;obtain ⟨r,b⟩:=uniq v.red v.blue h;exact Tmpl.ext r b
noncomputable def TFrame.real (p:TFrame H k)(q:{c // c∈p.keys}):Tmpl H.all:=Classical.choose (p.existsReal q)
theorem TFrame.realP(p:TFrame H k)(q:{c // c∈p.keys}):p.claim q.val (p.real q):=Classical.choose_spec (p.existsReal q)
noncomputable def TFrame.graphs(p:TFrame H k):List (Tmpl H.all):=p.keys.attach.map p.real
theorem TFrame.iffGraph(p:TFrame H k)(t:Tmpl H.all):t∈p.graphs ↔ Nonempty (TShape t.red t.blue k):=by
  constructor
  · rintro h;obtain ⟨q,_,rfl⟩:=List.mem_map.mp h;exact (p.realP q).1
  · rintro ⟨shape⟩;obtain ⟨q,hq,rep,_⟩:=enumeratesT H p.hk p.ord p.len (oldOfLocal H t) shape
    let c:{c // c∈p.keys}:=⟨q,hq⟩
    exact List.mem_map.mpr ⟨c,List.mem_attach _ _,((p.realP c).2.2.2 t rep).symm⟩
theorem TFrame.distinct(p:TFrame H k):p.graphs.Nodup:=by
  apply mapDistinct
  · intro c d eq
    have r:= (p.realP c).2.1
    have s:represents H.all k d.val.1 d.val.2 (p.real c).red (p.real c).blue:=by rw [eq];exact (p.realP d).2.1
    obtain ⟨fst,snd⟩:=keyUnique H p.hk p.ord (oldOfLocal H (p.real c)) c.property d.property r s
    exact Subtype.ext (Prod.ext fst snd)
  · have h:p.keys.Nodup:=codesNodup H (Nat.le_trans (by decide) p.hk) p.ord p.len
    have hh:(p.keys.attach.map Subtype.val).Nodup:=by rw [List.attach_map_subtype_val];exact h
    exact (List.pairwise_map.mp hh).imp (fun ne eq=>ne (congrArg Subtype.val eq))
theorem TFrame.weight(p:TFrame H k)(w:Nat):(p.graphs.map (Components.wt w)).sum=
    binom (4*k-2) (2*k-1)/2*(1+(1+w)*((2*k-1)*(2*k-1))):=by
  have equal:(p.graphs.map (Components.wt w))=p.keys.map (weightOn H.all w):=by
    unfold TFrame.graphs;rw [List.map_map]
    have e:(p.keys.attach.map (fun c=>Components.wt w (p.real c)))=p.keys.attach.map (fun c=>weightOn H.all w c.val):=by
      apply List.map_inj_left.mpr;intro c _;change w^edgeCount (p.real c).wild H.all=w^edgeCount (isWild c.val.2) H.all;rw [(p.realP c).2.2.1]
    exact e.trans (by simp)
  rw [equal];exact globalTWeight H (Nat.le_trans (by decide) p.hk) p.ord p.len w
#print axioms TFrame.iffGraph
#print axioms TFrame.distinct
#print axioms TFrame.weight
end A5.Components
