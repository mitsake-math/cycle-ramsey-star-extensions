import A5QuadrilateralMaximal
namespace A5.Quad
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def AtMostOne (G:Graph V)(v:V):Prop:=∀a b,G v a → G v b → a=b
def AwayMatching (G:Graph V)(v:V):Prop:=∀x a b,x≠v → a≠v → b≠v → G x a → G x b → a=b
def LeafAndMatching (F:Graph V):Prop:=∃v,AtMostOne F v ∧ AwayMatching F v

theorem lowIff (H:Host V)(G:Graph V)(v:V):degOn G v H.all≤1 ↔ AtMostOne G v:=by
  constructor
  · intro h a b e f
    apply Classical.byContradiction;intro ne
    have sub:[a,b]⊆neigh H G v:=by intro z m;rcases List.mem_cons.mp m with rfl|r;exact memNeigh.mpr e;obtain rfl:=List.mem_singleton.mp r;exact memNeigh.mpr f
    have up:=size_le (by simp [ne]:[a,b].Nodup) sub;rw [lenNeigh] at up;simp at up;omega
  · intro h;obtain ⟨w,hw⟩:=pick (P:=G v) v (fun _ _ e f ne=>ne (h _ _ e f))
    have sub:neigh H G v⊆[w]:=by intro z m;exact List.mem_singleton.mpr (hw z (memNeigh.mp m))
    exact size_le (ndNeigh H G v) sub

theorem leafOfLow {F R B:Graph V}{n:Nat}(s:Safe F R B n 4){v:V}(one:AtMostOne R v):
    LeafAndMatching F:=by
  classical
  have wild (i j:V):F i j → B i j:=fun e=>((s.2.2.2.1 i j).mp e).2
  have red (i j:V):F i j → R i j:=fun e=>((s.2.2.2.1 i j).mp e).1
  have uniq:=@uniqueCommon _ _ _ s.2.1 s.2.2.2.2.2
  by_cases full:∀i,i≠v → B v i
  · refine ⟨v,fun a b e f=>one a b (red _ _ e) (red _ _ f),?_⟩
    exact fun x a b xv av bv e f=>uniq xv (wild _ _ e) (full a av) (wild _ _ f) (full b bv)
  obtain ⟨z,zv,omitB⟩:∃z,z≠v ∧ ¬B v z:=by
    apply Classical.byContradiction;intro h;exact full (fun i iv=>Classical.byContradiction (fun no=>h ⟨i,iv,no⟩))
  have vz: R v z:=(s.2.2.1 v z (Ne.symm zv)).resolve_right omitB
  have nov (i:V):¬F v i:=by intro e;exact omitB ((one i z (red _ _ e) vz) ▸ wild _ _ e)
  have other (i:V)(iv:i≠v)(iz:i≠z): B v i:=(s.2.2.1 v i (Ne.symm iv)).resolve_left (fun r=>iz (one i z r vz))
  have nv (x i:V)(e:F x i): x≠v ∧ i≠v:=by
    constructor
    · intro h;subst x;exact nov i e
    · intro h;subst i;apply nov x;apply (s.2.2.2.1 v x).mpr;exact ⟨s.1.2 _ _ (red _ _ e),s.2.1.2 _ _ (wild _ _ e)⟩
  refine ⟨z,?_,?_⟩
  · intro a b e f
    exact uniq zv (wild _ _ e) (other a (nv _ _ e).2 (by rintro rfl;exact s.2.1.1 _ (wild _ _ e)))
      (wild _ _ f) (other b (nv _ _ f).2 (by rintro rfl;exact s.2.1.1 _ (wild _ _ f)))
  · intro x a b _ av bv e f
    exact uniq (nv _ _ e).1 (wild _ _ e) (other a (nv _ _ e).2 av) (wild _ _ f) (other b (nv _ _ f).2 bv)

theorem cycleFourVertices {G:Graph V}(c:Cycle G 4):
    ∃a b d e:V,[a,b,d,e].Nodup ∧ G a b ∧ G b d ∧ G d e ∧ G e a:=by
  obtain ⟨a,ha,_⟩:=fresh (bans:=[]) c.nd (by simp [c.len])
  let f:=iterateStep c.next a
  obtain ⟨ret,nd,_⟩:=cycleTrace c ha
  refine ⟨a,f 1,f 2,f 3,?_,c.edge a ha,c.edge _ (traceInside c ha 1),c.edge _ (traceInside c ha 2),?_⟩
  · exact nd
  · have e:G (f 3) (f 4):=c.edge _ (traceInside c ha 3)
    exact ret ▸ e

theorem awayNoFour {G:Graph V}(sg:Simple G){v:V}(h:AwayMatching G v) : ¬Nonempty (Cycle G 4):=by
  rintro ⟨c⟩;obtain ⟨a,b,d,e,nd,ab,bd,de,ea⟩:=cycleFourVertices c
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_or] at nd
  by_cases av:a=v
  · subst a;have:=h d b e (by grind) (by grind) (by grind) (sg.2 _ _ bd) de;grind
  by_cases bv:b=v
  · subst b;have:=h e d a (by grind) (by grind) av (sg.2 _ _ de) ea;grind
  by_cases dv:d=v
  · subst d;have:=h a e b av (by grind) bv (sg.2 _ _ ea) ab;grind
  have:=h b a d bv av dv (sg.2 _ _ ab) bd;grind

theorem safeOfLeaf (H:Host V){F:Graph V}(sf:Simple F){n:Nat}(_hn:6≤n)(order:H.all.length=n)
    (leaf:LeafAndMatching F) : ∃R B,Safe F R B n 4:=by
  obtain ⟨v,one,away⟩:=leaf
  let R:Graph V:=fun i j=>i≠j ∧ ((i≠v ∧ j≠v) ∨ F i j)
  let B:Graph V:=fun i j=>i≠j ∧ (i=v ∨ j=v ∨ F i j)
  have sr:Simple R:=⟨fun i h=>h.1 rfl,fun i j h=>⟨Ne.symm h.1,h.2.imp And.symm (sf.2 _ _)⟩⟩
  have sb:Simple B:=by
    refine ⟨fun i h=>h.1 rfl,?_⟩
    intro i j h;refine ⟨Ne.symm h.1,?_⟩;rcases h.2 with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr (sf.2 _ _ e))
  refine ⟨R,B,sr,sb,?_,?_,?_,?_⟩
  · intro i j ne;by_cases i=v <;> by_cases j=v <;> simp_all [R,B]
  · intro i j
    constructor
    · intro e;have ne:i≠j:=fun h=>sf.1 _ (h ▸ e);exact ⟨⟨ne,.inr e⟩,⟨ne,.inr (.inr e)⟩⟩
    · rintro ⟨⟨_,r|r⟩,⟨_,b⟩⟩
      · exact (b.resolve_left r.1).resolve_left r.2
      · exact r
  · rintro ⟨c⟩
    obtain ⟨z,zz⟩:=pick (P:=F v) v (fun a b x y ne=>ne (one a b x y))
    have leafR (x:V)(e:R v x):x=z:=zz _ (e.2.resolve_left (fun h=>h.1 rfl))
    have out:=leafOff c v z leafR (fun _ e=>leafR _ (sr.2 _ _ e))
    have le:=size_le (List.nodup_cons.mpr ⟨out,c.nd⟩) (w:=H.all) (fun x _=>H.full x)
    simp only [List.length_cons,c.len,order] at le;omega
  · exact awayNoFour sb (v:=v) (fun x a b xv av bv p q=>away _ _ _ xv av bv
      ((p.2.resolve_left xv).resolve_left av) ((q.2.resolve_left xv).resolve_left bv))
#print axioms lowIff
#print axioms leafOfLow
#print axioms awayNoFour
#print axioms safeOfLeaf
end A5.Quad
