import A5AppendixOddUpper
namespace A5.Quad
set_option grind.warning false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
noncomputable def neigh (H:Host V) (G:Graph V) (v:V) := H.all.filter (flagEdge G v)
@[simp] theorem memNeigh {H:Host V}{G:Graph V}{a b:V}: b∈neigh H G a ↔ G a b:=by simp [neigh,H.full]
theorem ndNeigh (H:Host V)(G:Graph V)(a:V):(neigh H G a).Nodup:=H.nd.filter _
theorem lenNeigh (H:Host V)(G:Graph V)(a:V):(neigh H G a).length=degOn G a H.all:=rfl
theorem uniqueCommon {G:Graph V}(sg:Simple G)(no:¬Nonempty (Cycle G 4)) {x y a b:V}
    (xy:x≠y)(xa:G x a)(ya:G y a)(xb:G x b)(yb:G y b):a=b:=by
  apply Classical.byContradiction;intro ab
  have p:x≠a:=fun h=>sg.1 x (h ▸ xa)
  have q:y≠a:=fun h=>sg.1 y (h ▸ ya)
  have r:x≠b:=fun h=>sg.1 x (h ▸ xb)
  have t:y≠b:=fun h=>sg.1 y (h ▸ yb)
  exact no (closeChain (a:=x) (l:=[a,y,b]) (by simp;grind) rfl (by decide) ⟨xa,sg.2 _ _ ya,yb,sg.2 _ _ xb⟩)

theorem maxOn (f:V→Nat)(u:List V)(a:V):∃v:V, ∀w,w∈a::u → f w≤f v :=by
  induction u generalizing a with
  | nil => exact ⟨a,by intro w h;simpa [List.mem_singleton.mp h]⟩
  | cons z T ih =>
    obtain ⟨b,h⟩:=ih z
    by_cases cmp:f a≤f b
    · exact ⟨b,fun w m=>(List.mem_cons.mp m).elim (fun e=>e ▸ cmp) (h w)⟩
    exact ⟨a,fun w m=>(List.mem_cons.mp m).elim (fun e=>e ▸ Nat.le_refl _) (fun r=>Nat.le_trans (h w r) (by omega))⟩

theorem flatLower (L:List V)(f:V→List V)(k:Nat)(h:∀x,x∈L → k≤(f x).length):
    L.length*k≤(L.flatMap f).length:=by
  induction L with
  | nil=>simp
  | cons a T ih=>
    have v:=h a (by simp)
    have u:=ih (fun x m=>h x (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,List.flatMap_cons,List.length_append,Nat.succ_mul];omega

theorem mooreBound (H:Host V){G:Graph V}(sg:Simple G)(no:¬Nonempty (Cycle G 4))(v:V)(k:Nat)
    (high:∀x,G v x → k+1≤degOn G x H.all) : (degOn G v H.all)*k+1≤H.all.length:=by
  classical
  let X:=neigh H G v
  let f (x:V):= (neigh H G x).erase v
  have m (x a:V):a∈f x ↔ a≠v ∧ G x a:=by
    simp [f,(ndNeigh H G x).mem_erase_iff]
  have nd:(X.flatMap f).Nodup:=by
    refine List.pairwise_flatMap.mpr ⟨fun x _=>(ndNeigh H G x).erase v,?_⟩
    apply List.Pairwise.imp_of_mem _ (ndNeigh H G v)
    intro x y xx yy ne a am b bm eq;subst b
    exact ((m _ _).mp am).1 ((uniqueCommon sg no ne (sg.2 _ _ (memNeigh.mp xx))
      (sg.2 _ _ (memNeigh.mp yy)) ((m _ _).mp am).2 ((m _ _).mp bm).2).symm)
  have low:=flatLower X f k (by
    intro x h
    have vx:=memNeigh.mp h
    have len:=List.length_erase_of_mem ((memNeigh (H:=H)).mpr (sg.2 _ _ vx))
    have hi:=high x vx
    change k≤((neigh H G x).erase v).length;rw [len,lenNeigh];omega)
  have dv:v∉X.flatMap f:=by
    intro e;obtain ⟨x,_,h⟩:=List.mem_flatMap.mp e
    exact ((m _ _).mp h).1 rfl
  have up:=size_le (List.nodup_cons.mpr ⟨dv,nd⟩) (w:=H.all) (fun z _=>H.full z)
  change degOn G v H.all*k≤_ at low
  simp only [List.length_cons] at up;omega

theorem maxNeighbours (H:Host V){G:Graph V}(sg:Simple G)(no:¬Nonempty (Cycle G 4))
    (big:8≤H.all.length)(ex:∃a b,G a b)
    (sat:∀a b,G a b → H.all.length≤degOn G a H.all+degOn G b H.all+1):
    ∃v, H.all.length≤degOn G v H.all+3 :=by
  obtain ⟨a,b,e⟩:=ex
  obtain ⟨v,hm⟩:=maxOn (fun i=>degOn G i H.all) H.all a
  have mx (i:V):degOn G i H.all≤degOn G v H.all:=hm i (List.mem_cons_of_mem _ (H.full i))
  refine ⟨v,?_⟩
  have ab:=sat a b e;have ma:=mx a;have mb:=mx b
  apply Classical.byContradiction;intro lo
  have m2:=mooreBound H sg no v 2 (fun x vx=>by have:=sat v x vx;omega)
  have m3:=mooreBound H sg no v 3 (fun x vx=>by have:=sat v x vx;omega)
  omega
#print axioms uniqueCommon
#print axioms mooreBound
#print axioms maxNeighbours
end A5.Quad
