import A5ConnectedBySize
namespace A5.CrossRows
open Components ColourWords
variable {V:Type} [DecidableEq V]
def read (x:V):List V→List Hue→Hue
  | a::l,h::c=>if x=a then h else read x l c
  | _,_=>.blue
theorem readOff {x:V}{u:List V}(m:x∉u)(c:List Hue):read x u c=.blue:=by
  induction u generalizing c with
  | nil=>rfl
  | cons a l ih=>cases c with
    | nil=>rfl
    | cons h c=>simp only [List.mem_cons,not_or] at m;simp [read,m.1,ih m.2]
theorem readMap (f:V→Hue){x:V}{u:List V}(m:x∈u):read x u (u.map f)=f x:=by
  induction u with
  | nil=>simp at m
  | cons a l ih=>
    by_cases e:x=a
    · simp [e,read]
    · simp [read,e,ih ((List.mem_cons.mp m).resolve_left e)]
theorem mapRead {u:List V}(nd:u.Nodup)(c:List Hue)(eq:c.length=u.length):
    u.map (fun x=>read x u c)=c:=by
  induction u generalizing c with
  | nil=>simp at eq;subst c;rfl
  | cons a u ih=>
    cases c with
    | nil=>simp at eq
    | cons h c=>
      have n:=List.nodup_cons.mp nd;have l:c.length=u.length:=by simpa using eq
      have s:u.map (fun x=>read x (a::u) (h::c))=u.map (fun x=>read x u c):=by
        apply List.map_inj_left.mpr;intro x mx;have ne:x≠a:=fun e=>n.1 (e ▸ mx);simp [read,ne]
      rw [List.map_cons,s,ih n.2 c l];simp [read]
abbrev Mark (V:Type):=Option (V×List Hue)
def paint (u:List V):Mark V→V→V→Hue
  | none,_,_=>.blue
  | some (r,c),x,v=>if v=r then read x u c else .blue
omit [DecidableEq V] in
theorem choiceSome {r:V}{c:List Hue}{roots:List V}{n:Nat}:
   some (r,c)∈choices roots n ↔ r∈roots ∧ c.length=n ∧ c≠List.replicate n Hue.blue:=by
  simp [choices,activeWords,memWords]
private theorem witness {u:List V}(nd:u.Nodup){c:List Hue}(le:c.length=u.length)(ne:c≠List.replicate u.length Hue.blue):
    ∃x,x∈u ∧ read x u c≠.blue:=by
  classical
  apply Classical.byContradiction;intro no
  have e: u.map (fun x=>read x u c)=u.map (fun _=>Hue.blue):=by
    apply List.map_inj_left.mpr;intro x mx;apply Classical.byContradiction;intro bad;exact no ⟨x,mx,bad⟩
  rw [mapRead nd c le] at e;apply ne;apply e.trans
  clear e no ne le c nd;induction u with|nil=>rfl|cons a l ih=>simp [List.replicate_succ,ih]
theorem paintInj {u roots:List V}(nd:u.Nodup){p q:Mark V}(hp:p∈choices roots u.length)(hq:q∈choices roots u.length)
    (eq:paint u p=paint u q):p=q:=by
  cases p with
  | none=>cases q with
    | none=>rfl
    | some q=>obtain ⟨r,c⟩:=q;obtain ⟨_,l,n⟩:=choiceSome.mp hq
              obtain ⟨x,_,z⟩:=witness nd l n;exact False.elim (z (by simpa [paint] using (congrFun (congrFun eq x) r).symm))
  | some p=>obtain ⟨r,c⟩:=p;obtain ⟨_,lc,nc⟩:=choiceSome.mp hp;obtain ⟨x,_,z⟩:=witness nd lc nc
            cases q with
            | none=>exact False.elim (z (by simpa [paint] using congrFun (congrFun eq x) r))
            | some q=>obtain ⟨s,d⟩:=q;obtain ⟨_,ld,_⟩:=choiceSome.mp hq
                      have rs:r=s:=by
                        apply Classical.byContradiction;intro ne;apply z;simpa [paint,ne] using congrFun (congrFun eq x) r
                      subst s
                      have e:u.map (fun v=>read v u c)=u.map (fun v=>read v u d):=by
                        apply List.map_inj_left.mpr;intro v _;simpa [paint] using congrFun (congrFun eq v) r
                      rw [mapRead nd c lc,mapRead nd d ld] at e;rw [e]
def supported (roots u:List V)(g:V→V→Hue):Prop:=∀x i,g x i≠.blue→x∈u ∧ i∈roots
def exclusive (g:V→V→Hue):Prop:=∀x y i j,g x i≠.blue→g y j≠.blue→i=j
theorem encodeRow {roots u:List V}(g:V→V→Hue)(sup:supported roots u g)(one:exclusive g):
    ∃m,m∈choices roots u.length ∧ paint u m=g:=by
  classical
  by_cases h:∃x r,g x r≠.blue
  · obtain ⟨z,r,hz⟩:=h
    let c:=u.map (fun x=>g x r)
    have nc:c≠List.replicate u.length Hue.blue:=by
      intro e;have mem:g z r∈c:=List.mem_map.mpr ⟨z,(sup _ _ hz).1,rfl⟩;rw [e] at mem;exact hz (List.eq_of_mem_replicate mem)
    refine ⟨some (r,c),choiceSome.mpr ⟨(sup _ _ hz).2,List.length_map ..,nc⟩,?_⟩
    funext x i;by_cases er:i=r
    · subst i;by_cases mx:x∈u
      · simpa [paint,c] using readMap (fun v=>g v r) mx
      · have b:g x r=.blue:=Classical.byContradiction (fun ne=>mx (sup _ _ ne).1)
        simp [paint,readOff mx,b]
    · have b:g x i=.blue:=Classical.byContradiction (fun ne=>er (one _ _ _ _ ne hz))
      simp [paint,er,b]
  · refine ⟨none,List.mem_cons_self ..,?_⟩;funext x i;exact Eq.symm (Classical.byContradiction (fun ne=>h ⟨x,i,ne⟩))
#print axioms paintInj
#print axioms encodeRow
end A5.CrossRows
