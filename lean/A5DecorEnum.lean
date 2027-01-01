import A5DecorInverse
namespace A5.Components
open TCount ColourWords CrossRows
variable {V:Type} [DecidableEq V]
def emptyT: Tmpl ([]:List V) where
  red _ _:=False
  blue _ _:=False
  sr:=⟨fun _ h=>h,fun _ _ h=>h⟩
  sb:=⟨fun _ h=>h,fun _ _ h=>h⟩
  lr _ _ h:=False.elim h
  lb _ _ h:=False.elim h
  covers _ _ m:=False.elim (List.not_mem_nil m)
def emptyD (roots:List V):Decor roots [] where
  t:=emptyT
  g _ _:=.blue
  support _ _ h:=False.elim (h rfl)
  compatible _ _ _ _ h:=False.elim (h rfl)
omit [DecidableEq V] in
theorem emptyDUnique {roots:List V}(d:Decor roots []):d=emptyD roots:=by
  apply Decor.ext
  · apply Tmpl.ext <;> funext x y <;> apply propext
    · exact ⟨fun h=>List.not_mem_nil (d.t.lr _ _ h).1,False.elim⟩
    · exact ⟨fun h=>List.not_mem_nil (d.t.lb _ _ h).1,False.elim⟩
  · funext x r;exact Classical.byContradiction (fun h=>List.not_mem_nil (d.support x r h).1)
private theorem attachNoDup {α:Type}{s:List α}(nd:s.Nodup):s.attach.Nodup:=by
  have p:List.Pairwise (fun a b:{x // x∈s}=>a.val≠b.val) s.attach:=List.pairwise_map.mp (by simpa using nd:(s.attach.map Subtype.val).Nodup)
  exact p.imp (fun ne e=>ne (congrArg Subtype.val e))
noncomputable def decorCell {a:V}{roots l:List V}(nd:(a::l).Nodup)(X:Key a l)(v:List (Decor roots (rest (a::l) X.val))):List (Decor roots (a::l)):=
  (connL a X.val (insideND X nd)).flatMap (fun L=>(choices roots X.val.length).attach.flatMap (fun m=>v.map (fun d=>glue (incl X) L m.val m.property d)))
theorem short {a:V}{l:List V}(nd:(a::l).Nodup)(X:Key a l):(rest (a::l) X.val).length<(a::l).length:=by
  rw [complementSize nd (valid X),List.length_cons];omega
noncomputable def enumD (roots:List V):(u:List V)→u.Nodup→List (Decor roots u)
  | [],_=>[emptyD roots]
  | a::l,nd=>(keysOf a l).attach.flatMap (fun X=>decorCell nd X (enumD roots (rest (a::l) X.val) (outsideND X nd)))
termination_by u _=>u.length
decreasing_by exact short nd X
theorem enumDmem {roots:List V}(u:List V)(nu:u.Nodup)(d:Decor roots u):d∈enumD roots u nu:=by
  cases u with
  | nil=>rw [enumD];simp [emptyDUnique d]
  | cons a l=>
    let X:Key a l:=⟨blockOf d.t a,keyIff.mpr (rootKey d.t)⟩
    obtain ⟨m,ok,covers⟩:=splitMark d
    let L:=(take d.t).left
    let R:=d.restr (rest (a::l) X.val) (fun _ z=>(restIff.mp z).1)
    rw [enumD];refine List.mem_flatMap.mpr ⟨X,List.mem_attach ..,List.mem_flatMap.mpr ⟨L,memConn.mpr (take d.t).connected,?_⟩⟩
    exact List.mem_flatMap.mpr ⟨⟨m,ok⟩,List.mem_attach ..,List.mem_map.mpr ⟨R,enumDmem _ (outsideND X nu) R,covers⟩⟩
termination_by u.length
decreasing_by subst_vars;exact short nu X
theorem decorCellKey {a:V}{l roots:List V}(nd:(a::l).Nodup)(X:Key a l){v:List (Decor roots (rest (a::l) X.val))}{d:Decor roots (a::l)}(h:d∈decorCell nd X v):blockOf d.t a=X.val:=by
  obtain ⟨L,ml,m⟩:=List.mem_flatMap.mp h;obtain ⟨p,_,b⟩:=List.mem_flatMap.mp m;obtain ⟨R,_,rfl⟩:=List.mem_map.mp b
  exact joinedKey (incl X) (anchoredCanonical nd (valid X)) (anchoredSize (valid X)).2.1 L R.t (memConn.mp ml)
theorem decorCellND {a:V}{l roots:List V}(nr:roots.Nodup)(nd:(a::l).Nodup)(X:Key a l){v:List (Decor roots (rest (a::l) X.val))}(nv:v.Nodup):
    (decorCell nd X v).Nodup:=by
  let marks:=(choices roots X.val.length).attach
  let f (L:Tmpl X.val)(m:{p // p∈choices roots X.val.length}):=v.map (fun d=>glue (incl X) L m.val m.property d)
  have mnd:marks.Nodup:=attachNoDup (choiceND _ nr _)
  have sub (L:Tmpl X.val):(marks.flatMap (f L)).Nodup:=by
    refine List.pairwise_flatMap.mpr ⟨fun m _=>mapDistinct (fun A B eq=>(glueInject (incl X) (insideND X nd) L L m.val m.val m.property m.property A B eq).2.2) nv,?_⟩
    apply mnd.imp;intro p q ne x mx y my eq;obtain ⟨A,_,rfl⟩:=List.mem_map.mp mx;obtain ⟨B,_,rfl⟩:=List.mem_map.mp my
    exact ne (Subtype.ext (glueInject (incl X) (insideND X nd) L L _ _ p.property q.property A B eq).2.1)
  refine List.pairwise_flatMap.mpr ⟨fun L _=>sub L,?_⟩
  apply (connND (a:=a) (nd:=insideND X nd)).imp;intro L M ne x mx y my eq
  obtain ⟨p,_,q⟩:=List.mem_flatMap.mp mx;obtain ⟨A,_,rfl⟩:=List.mem_map.mp q
  obtain ⟨s,_,z⟩:=List.mem_flatMap.mp my;obtain ⟨B,_,rfl⟩:=List.mem_map.mp z
  exact ne (glueInject (incl X) (insideND X nd) _ _ _ _ p.property s.property A B eq).1
theorem enumDnd {roots:List V}(nr:roots.Nodup)(u:List V)(nu:u.Nodup):(enumD roots u nu).Nodup:=by
  cases u with
  | nil=>rw [enumD];simp
  | cons a l=>
    rw [enumD];refine List.pairwise_flatMap.mpr ⟨fun X _=>decorCellND nr nu X (enumDnd nr _ (outsideND X nu)),?_⟩
    refine (attachNoDup (keysND nu)).imp (fun ne x mx y my eq=>ne ?_)
    exact Subtype.ext ((decorCellKey nu _ mx).symm.trans (eq ▸ decorCellKey nu _ my))
termination_by u.length
decreasing_by subst_vars;exact short nu X
#print axioms enumDmem
#print axioms enumDnd
end A5.Components
