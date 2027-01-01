import A5AppWild5C3
import A5AppWild5C4
import A5AppOrd6C3
import A5OrdinaryOrder
namespace A5.App
set_option grind.warning false
variable {V:Type} [DecidableEq V]
theorem markedSlots (H:Host V) {x y:V} (ne:x≠y) (cap:5≤H.all.length) :
    ∃u:Fin 5→V,(∀i j,u i=u j → i=j) ∧ u 0=x ∧ u 1=y:=by
  obtain ⟨f,inj,fr⟩:=freshSlots H.all [x,y] H.nd 3 (by simpa)
  have z:([x,y,f 0,f 1,f 2]:List V).Nodup:=by
    have h0: f 0≠x ∧ f 0≠y:=by simpa using (fr 0).2
    have h1: f 1≠x ∧ f 1≠y:=by simpa using (fr 1).2
    have h2: f 2≠x ∧ f 2≠y:=by simpa using (fr 2).2
    have n01:f 0≠f 1:=fun e => (by decide : (0:Fin 3)≠1) (inj _ _ e)
    have n02:f 0≠f 2:=fun e => (by decide : (0:Fin 3)≠2) (inj _ _ e)
    have n12:f 1≠f 2:=fun e => (by decide : (1:Fin 3)≠2) (inj _ _ e)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,and_true,or_false]
    grind
  exact ⟨entry [x,y,f 0,f 1,f 2] (Nat.le_refl 5 : 5≤[x,y,f 0,f 1,f 2].length),entryInj z _,rfl,rfl⟩
omit [DecidableEq V] in
theorem ban3 {k:Nat} (G:Graph V) (no:¬Nonempty (Cycle G 3)) (u:Fin k→V) (inj:∀i j,u i=u j → i=j) :
    ∀a b c,[a,b,c].Nodup → G (u a) (u b) → G (u b) (u c) → G (u c) (u a) → False:=by
  intro a b c nd ea eb ec
  classical
  exact no (closeChain (a:=u a) (l:=[u b,u c]) (mapDistinct inj nd) rfl (by decide) ⟨ea,eb,ec⟩)
theorem emptyFiveC3 (H:Host V) {F R B:Graph V} (safe:Safe F R B 3 3) (cap:5≤H.all.length) : ∀x y,¬F x y:=by
  obtain ⟨sr,sb,co,wi,nr,nb⟩:=safe
  intro x y h
  obtain ⟨er,eb⟩:=(wi x y).mp h
  obtain ⟨u,i,h0,h1⟩:=markedSlots H (x:=x) (y:=y) (fun e=>sr.1 y (e ▸ er)) cap
  exact wild5C3 (fun j k=>R (u j) (u k)) (fun j k=>B (u j) (u k)) (fun j k=>sr.2 _ _) (fun j k=>sb.2 _ _) (fun j k n=>co _ _ (fun e=>n (i _ _ e))) (by simpa [h0,h1] using er) (by simpa [h0,h1] using eb) (ban3 R nr u i) (ban3 B nb u i)
#print axioms emptyFiveC3
omit [DecidableEq V] in
theorem ban4 {k:Nat} (G:Graph V) (no:¬Nonempty (Cycle G 4)) (u:Fin k→V) (inj:∀i j,u i=u j → i=j) :
    ∀a b c d,[a,b,c,d].Nodup → G (u a) (u b) → G (u b) (u c) → G (u c) (u d) → G (u d) (u a) → False:=by
  intro a b c d nd ea eb ec ed
  classical
  exact no (closeChain (a:=u a) (l:=[u b,u c,u d]) (mapDistinct inj nd) rfl (by decide) ⟨ea,eb,ec,ed⟩)
theorem emptyFiveC4 (H:Host V) {F R B:Graph V} (safe:Safe F R B 4 4) (cap:5≤H.all.length) : ∀x y,¬F x y:=by
  obtain ⟨sr,sb,co,wi,nr,nb⟩:=safe
  intro x y h
  obtain ⟨er,eb⟩:=(wi x y).mp h
  obtain ⟨u,i,h0,h1⟩:=markedSlots H (x:=x) (y:=y) (fun e=>sr.1 y (e ▸ er)) cap
  exact wild5C4 (fun j k=>R (u j) (u k)) (fun j k=>B (u j) (u k)) (fun j k=>sr.2 _ _) (fun j k=>sb.2 _ _) (fun j k n=>co _ _ (fun e=>n (i _ _ e))) (by simpa [h0,h1] using er) (by simpa [h0,h1] using eb) (ban4 R nr u i) (ban4 B nb u i)
#print axioms emptyFiveC4
omit [DecidableEq V] in
theorem ordinaryTriangleUpper (H:Host V) (G:Graph V) (sg:Simple G) (cap:6≤H.all.length):Mono G (ComplementGraph G) 3:=by
  apply Classical.byContradiction;intro h
  let u:=entry H.all cap
  have i:=entryInj H.nd cap
  let B:=ComplementGraph G
  have sb:=simpleComplement sg
  exact ordinary6C3 (fun j k=>G (u j) (u k)) (fun j k=>B (u j) (u k)) (fun j k=>sg.2 _ _) (fun j k=>sb.2 _ _) (fun j k n=>coverComplement G _ _ (fun e=>n (i _ _ e))) (ban3 G (fun e=>h (.inl e)) u i) (ban3 B (fun e=>h (.inr e)) u i)
#print axioms ordinaryTriangleUpper
end A5.App

