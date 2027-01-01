import A5FourTriangle
import A5Gap3Cert
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
private theorem deckShuffle {t x y z u v p q i j : V} (h : [t,x,y,z,u,v,p,q,i,j].Nodup) :
    [t,v,u,x,i,y,j,z,p,q].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,and_true] at h ⊢
  repeat' constructor <;> grind

omit [DecidableEq V] in
private theorem orientTo {G : Graph V} (sg : Simple G) {a b x : V} (ab : G a b) (e : G x a ∨ G x b) :
    ∃ i j, Pair a b i j ∧ G x i ∧ G i j := by
  rcases e with h|h
  · exact ⟨a,b,.inl ⟨rfl,rfl⟩,h,ab⟩
  exact ⟨b,a,.inr ⟨rfl,rfl⟩,h,sg.2 _ _ ab⟩

theorem fourEdges {R B : Graph V} (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {U X : List V} (nu : U.Nodup) (nx : X.Nodup) (lu : 9≤U.length) (lx : 4≤X.length)
    (off : ∀ x, x∈X → x∉U) (two : AtMostTwoOn R X U)
    {t a b c d : V} (mt : t∈X) (ns : [a,b,c,d].Nodup) (su : [a,b,c,d]⊆U)
    (ab : B a b) (cd : B c d) (tc : ∀ v, v∈[a,b,c,d] → B t v)
    (others : ∀ x, x∈X → x≠t → (B x a ∨ B x b) ∧ (B x c ∨ B x d)) : Nonempty (Cycle B 10) := by
  obtain ⟨f,inj,fs⟩ := freshSlots U [a,b,c,d] nu 5 (by simp; omega)
  obtain ⟨g,ginj,gs⟩ := freshSlots X [t] nx 3 (by simp; omega)
  have both (i : Fin 3) : g i∈X ∧ g i≠t := by simpa using gs i
  let p : Gap3.P := fun u i => R (g u) (f i)
  apply Classical.byContradiction; intro no; apply Gap3.impossible (p:=p)
  constructor
  · intro u i j k nd ri rj rk
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
    exact two (g u) (both u).1 (f i) (f j) (f k) (fs i).1 (fs j).1 (fs k).1
      (fun e => nd.1.1 (inj _ _ e)) (fun e => nd.1.2.1 (inj _ _ e)) (fun e => nd.2.1.1 (inj _ _ e)) ri rj rk
  intro x y z i j ord nd n1 n2 n3 n4
  have born (u : Fin 3) (v : Fin 5) (nr : ¬p u v) : B (g u) (f v) :=
    (cover (g u) (f v) (fun eq => off (g u) (both u).1 (eq ▸ (fs v).1))).resolve_left nr
  obtain ⟨a',b',ord1,xa,e1⟩ := orientTo sb ab (others (g x) (both x).1 (both x).2).1
  obtain ⟨c',d',ord2,zc,e2⟩ := orientTo sb cd (others (g z) (both z).1 (both z).2).2
  have perm (i : V) : i∈[a',b',c',d'] ↔ i∈[a,b,c,d] := by
    unfold Pair at ord1 ord2
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    rcases ord1 with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases ord2 with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
      simp [h1,h2,h3,h4,or_comm,or_left_comm,or_assoc]
  have inn : [a',b',c',d'].Nodup := by
    unfold Pair at ord1 ord2
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at ns ⊢; repeat' constructor <;> grind
  have tn : t∉[g x,g y,g z] := by simp [Ne.symm (both x).2,Ne.symm (both y).2,Ne.symm (both z).2]
  have outside : [t,g x,g y,g z].Nodup := List.nodup_cons.mpr ⟨tn,mapDistinct ginj ord⟩
  have newin : ([a',b',c',d']++[f i,f j]).Nodup := List.pairwise_append.mpr ⟨inn,mapDistinct inj nd,by
    intro v mv w mw eq; subst v
    have forbidden := (perm w).mp mv
    simp at mw; rcases mw with rfl|rfl <;> exact (fs _).2 forbidden⟩
  have total : ([t,g x,g y,g z]++[a',b',c',d',f i,f j]).Nodup := List.pairwise_append.mpr ⟨outside,newin,by
    intro v mv w mw eq; subst v
    have old : w∈X := by simp at mv; rcases mv with rfl|rfl|rfl|rfl <;> first | exact mt | exact (both _).1
    apply off w old
    rcases List.mem_append.mp (show w∈[a',b',c',d']++[f i,f j] from mw) with old|new'
    · exact su ((perm w).mp old)
    simp at new'; rcases new' with rfl|rfl <;> exact (fs _).1⟩
  have tb := tc b' ((perm b').mp (by simp)); have td := tc d' ((perm d').mp (by simp))
  exact no (closeChain (deckShuffle total) rfl (by decide)
    ⟨tb,sb.2 _ _ e1,sb.2 _ _ xa,born x i n1,sb.2 _ _ (born y i n2),born y j n3,
     sb.2 _ _ (born z j n4),zc,e2,sb.2 _ _ td⟩)
#print axioms fourEdges
end A5
