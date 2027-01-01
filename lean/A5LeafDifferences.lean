import A5MarkedOnHost
namespace A5.Components
variable {V:Type} [DecidableEq V]
def LeafAvoid(G:Graph V)(E:List V):Prop:=∀x,x∈E→¬LeafAt G x
def MarkAvoid(U I E:List V)(G:Graph V):Prop:=ConnectedOn G U ∧ Marked G I ∧ LeafAvoid G E
def diffTable(f:Nat→Int):Nat→Nat→Int
  | 0,i=>f i
  | t+1,i=>diffTable f t i-diffTable f t (i+1)
theorem avoidCount(U E:List V)(nu:U.Nodup)(lg:3≤U.length)(I:List V)(nd:(E++I).Nodup)(inc:E++I⊆U):
    (countS (allGraphs U nu) (MarkAvoid U I E):Int)=diffTable (fun i=>(fixedLeafNumber U.length i:Int)) E.length I.length:=by
  classical
  induction E generalizing I with
  | nil=>
    have h:countS (allGraphs U nu) (MarkAvoid U I [])=countS (allGraphs U nu) (fun G=>ConnectedOn G U ∧ Marked G I):=by
      apply countEq;intro G _;simp [MarkAvoid,LeafAvoid]
    rw [h,markedOnHost U I nu nd inc lg];rfl
  | cons a E ih=>
    have off:a∉E++I:=(List.nodup_cons.mp nd).1;have small:(E++I).Nodup:=(List.nodup_cons.mp nd).2
    have side:E++I⊆U:=fun x m=>inc (List.mem_cons_of_mem _ m)
    have inside:a∈U:=inc (List.mem_cons_self)
    obtain ⟨ne,ni,di⟩:=List.pairwise_append.mp small
    have n2:(E++a::I).Nodup:=by
      refine List.pairwise_append.mpr ⟨ne,List.nodup_cons.mpr ⟨fun m=>off (List.mem_append_right _ m),ni⟩,?_⟩
      intro x mx y my;rcases List.mem_cons.mp my with rfl|m
      · exact fun e=>off (List.mem_append_left _ (e ▸ mx))
      · exact di x mx y m
    have s2:E++a::I⊆U:=by
      intro x m;rcases List.mem_append.mp m with m|m
      · exact side (List.mem_append_left _ m)
      · rcases List.mem_cons.mp m with rfl|m;exact inside;exact side (List.mem_append_right _ m)
    let A:=allGraphs U nu
    have part:countS A (MarkAvoid U I E)=countS A (MarkAvoid U I (a::E))+countS A (MarkAvoid U (a::I) E):=by
      have dc:=countSplit A (MarkAvoid U I (a::E)) (MarkAvoid U (a::I) E) (fun G _ l r=>l.2.2 a List.mem_cons_self (r.2.1 a List.mem_cons_self))
      rw [←dc];apply countEq;intro G _;constructor
      · rintro ⟨co,mi,ae⟩;by_cases la:LeafAt G a
        · exact .inr ⟨co,fun x m=>(List.mem_cons.mp m).elim (fun e=>e ▸ la) (mi x),ae⟩
        · exact .inl ⟨co,mi,fun x m=>(List.mem_cons.mp m).elim (fun e=>e ▸ la) (ae x)⟩
      · rintro (⟨co,mi,ae⟩|⟨co,mi,ae⟩)
        · exact ⟨co,mi,fun x m=>ae x (List.mem_cons_of_mem _ m)⟩
        · exact ⟨co,fun x m=>mi x (List.mem_cons_of_mem _ m),ae⟩
    have e1:=ih I small side;have e2:=ih (a::I) n2 s2
    change (countS A (MarkAvoid U I (a::E)):Int)=_ 
    simp only [List.length_cons,diffTable] at e2 ⊢
    change (countS A (MarkAvoid U I E):Int)=_ at e1
    change (countS A (MarkAvoid U (a::I) E):Int)=_ at e2
    omega
theorem leafUnionCount(U:List V)(nu:U.Nodup)(lg:3≤U.length):
    (countS (allGraphs U nu) (fun G=>ConnectedOn G U ∧ ∃x,x∈U ∧ LeafAt G x):Int)=
    (ordinaryC U.length:Int)-diffTable (fun i=>(fixedLeafNumber U.length i:Int)) U.length 0:=by
  classical
  let A:=allGraphs U nu
  have all0:=markedOnHost U [] nu (by simp) (by simp) lg
  have all:countS A (fun G=>ConnectedOn G U)=ordinaryC U.length:=by
    apply Eq.trans _ (Eq.trans all0 (by simp [fixedLeafNumber]));apply countEq;intro G _;simp [Marked]
  have z:=avoidCount U U nu lg [] (by simpa using nu) (by simp)
  have part:countS A (fun G=>ConnectedOn G U)=countS A (fun G=>ConnectedOn G U ∧ ∃x,x∈U ∧ LeafAt G x)+countS A (MarkAvoid U [] U):=by
    rw [←countSplit A _ _ (fun G _ l r=>by obtain ⟨x,m,e⟩:=l.2;exact r.2.2 x m e)]
    apply countEq;intro G _;constructor
    · intro co;by_cases yes:∃x,x∈U ∧ LeafAt G x
      · exact .inl ⟨co,yes⟩
      · exact .inr ⟨co,by simp [Marked],fun x m e=>yes ⟨x,m,e⟩⟩
    · exact fun h=>h.elim And.left And.left
  change (countS A (MarkAvoid U [] U):Int)=_ at z
  change (countS A (fun G=>ConnectedOn G U ∧ ∃x,x∈U ∧ LeafAt G x):Int)=_
  simp only [List.length_nil] at z;omega
#print axioms leafUnionCount
end A5.Components
