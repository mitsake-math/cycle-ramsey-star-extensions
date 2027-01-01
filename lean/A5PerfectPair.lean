import A5ProbabilityBound
namespace A5.Components
variable {V:Type} [DecidableEq V]
def Perfect(G:Graph V)(u:List V):Prop:=Simple G ∧ Supported G u ∧ MatchingEdges G ∧ NoIsolates G u
noncomputable def perfects(u:List V)(nd:u.Nodup):List (Graph V):=by
  classical exact (allGraphs u nd).filter (fun G=>decide (MatchingEdges G ∧ NoIsolates G u))
theorem perfectsIff{u:List V}(nd:u.Nodup)(G:Graph V):G∈perfects u nd ↔ Perfect G u:=by
  classical simp [perfects,Perfect,allGraphsIff,and_assoc]
theorem perfectsND{u:List V}(nd:u.Nodup):(perfects u nd).Nodup:=(allGraphsSize nd).1.filter _
def addMate(a b:V)(G:Graph V):Graph V:=fun x y=>Pair a b x y ∨ G x y
theorem cellsSides{a b:V}{l:List V}(nd:(a::l).Nodup)(_mb:b∈l)(x:V):x∈l.erase b ↔ x∈a::l ∧ x≠a ∧ x≠b:=by
  obtain ⟨na,nl⟩:=List.nodup_cons.mp nd
  constructor
  · intro m;have ml:=List.mem_of_mem_erase m;exact ⟨List.mem_cons_of_mem _ ml,fun e=>na (e ▸ ml),fun e=>nl.not_mem_erase (e ▸ m)⟩
  · rintro ⟨w,xa,xb⟩;exact (List.mem_erase_of_ne xb).mpr ((List.mem_cons.mp w).resolve_left xa)
theorem noMate{a b:V}{l:List V}(nd:(a::l).Nodup)(mb:b∈l){G:Graph V}(sp:Supported G (l.erase b)){x y:V}(ed:G x y):¬Pair a b x y:=by
  have out:=((cellsSides nd mb _).mp (sp _ _ ed).1).2
  rintro (⟨p,_⟩|⟨p,_⟩);exact out.1 p;exact out.2 p
theorem addRemove{a b:V}{l:List V}(nd:(a::l).Nodup)(mb:b∈l){G:Graph V}(sp:Supported G (l.erase b)):dropEdge (addMate a b G) a b=G:=by
  funext x y;apply propext;exact ⟨fun h=>h.1.resolve_left h.2,fun e=>⟨.inr e,noMate nd mb sp e⟩⟩
omit [DecidableEq V] in
theorem removeAdd{a b:V}{G:Graph V}(s:Simple G)(ab:G a b):addMate a b (dropEdge G a b)=G:=by
  classical funext x y;apply propext;constructor
  · rintro (h|h);rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ab;exact s.2 _ _ ab;exact h.1
  · intro e;by_cases h:Pair a b x y;exact .inl h;exact .inr ⟨e,h⟩
theorem shrinkPerfect{a b:V}{l:List V}(nd:(a::l).Nodup)(mb:b∈l){G:Graph V}(good:Perfect G (a::l))(ab:G a b):
    Perfect (dropEdge G a b) (l.erase b):=by
  obtain ⟨sg,sp,mt,act⟩:=good;have ba:=sg.2 _ _ ab
  have out(x y:V)(e:dropEdge G a b x y):x∈l.erase b:=by
    apply (cellsSides nd mb _).mpr
    exact ⟨(sp _ _ e.1).1,fun eq=>e.2 (.inl ⟨eq,mt _ _ _ (eq ▸ e.1) ab⟩),fun eq=>e.2 (.inr ⟨eq,mt _ _ _ (eq ▸ e.1) ba⟩)⟩
  have sd:=simpleDrop sg a b
  refine ⟨sd,fun x y h=>⟨out _ _ h,out _ _ (sd.2 x y h)⟩,dropMatching mt a b,?_⟩
  intro x mx;have cx:=(cellsSides nd mb _).mp mx;obtain ⟨y,g⟩:=act x cx.1
  refine ⟨y,g,?_⟩;rintro (⟨i,_⟩|⟨i,_⟩);exact cx.2.1 i;exact cx.2.2 i
theorem growPerfect{a b:V}{l:List V}(nd:(a::l).Nodup)(mb:b∈l){G:Graph V}(good:Perfect G (l.erase b)):
    Perfect (addMate a b G) (a::l):=by
  classical
  obtain ⟨sg,sp,mt,ac⟩:=good;have dab:a≠b:=fun h=>(List.nodup_cons.mp nd).1 (h.symm ▸ mb)
  have ext(x y:V)(e:G x y):x≠a ∧ x≠b:=((cellsSides nd mb _).mp (sp _ _ e).1).2
  have ma:a∈a::l:=List.mem_cons_self;have mb':b∈a::l:=List.mem_cons_of_mem _ mb
  have s:Simple (addMate a b G):=by
    constructor
    · rintro x (h|h);rcases h with ⟨m,n⟩|⟨m,n⟩;exact dab (m.symm.trans n);exact dab (n.symm.trans m);exact sg.1 _ h
    · rintro x y (h|h);exact .inl ((ColourWords.hitSymm x y (a,b)).mp h);exact .inr (sg.2 _ _ h)
  refine ⟨s,?_,?_,?_⟩
  · rintro x y (h|h);rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ⟨ma,mb'⟩;exact ⟨mb',ma⟩
    exact ⟨((cellsSides nd mb _).mp (sp _ _ h).1).1,((cellsSides nd mb _).mp (sp _ _ h).2).1⟩
  · rintro x y z (p|p) (q|q)
    · unfold Pair at p q;rcases p with ⟨h,j⟩|⟨h,j⟩ <;> rcases q with ⟨i,k⟩|⟨i,k⟩ <;> simp_all
    · have n:=ext _ _ q;rcases p with ⟨h,_⟩|⟨h,_⟩;exact False.elim (n.1 h);exact False.elim (n.2 h)
    · have n:=ext _ _ p;rcases q with ⟨h,_⟩|⟨h,_⟩;exact False.elim (n.1 h);exact False.elim (n.2 h)
    · exact mt x y z p q
  · intro x mx
    by_cases xa:x=a
    · exact ⟨b,.inl (.inl ⟨xa,rfl⟩)⟩
    by_cases xb:x=b
    · exact ⟨a,.inl (.inr ⟨xb,rfl⟩)⟩
    obtain ⟨y,h⟩:=ac x ((cellsSides nd mb _).mpr ⟨mx,xa,xb⟩);exact ⟨y,.inr h⟩
#print axioms shrinkPerfect
#print axioms growPerfect
end A5.Components
