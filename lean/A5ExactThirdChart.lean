import A5ClosedSix
import A5EntirePartition
import A5OrdinaryCertified
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1700000
variable {V:Type} [DecidableEq V]
/-- Ordered witnesses for paper case III. X=[x,y], U=[d,e,a,b,c], W=[a,b,c].
On three vertices, two distinct undirected edges can always be named ab,bc. -/
structure PaperThird (R B:Graph V) where
  x:V
  y:V
  d:V
  e:V
  a:V
  b:V
  c:V
  nd:[x,y,d,e,a,b,c].Nodup
  full:∀i,i∈[x,y,d,e,a,b,c]
  redCross:∀z,z∈[x,y]→∀i,i∈[d,e,a,b,c]→R z i→(z=x ∧ i=d) ∨ (z=y ∧ i=e)
  blueMissing:∀z,z∈[x,y]→∀i,i∈[d,e,a,b,c]→(¬B z i ↔ (z=x ∧ i=d) ∨ (z=y ∧ i=e))
  inside:∀i j,i∈[d,e,a,b,c]→j∈[d,e,a,b,c]→B i j→i∈[a,b,c] ∧ j∈[a,b,c]
  path:B a b ∧ B b c
  exclude:R x y→∀i j,i∈[a,b,c]→j∈[a,b,c]→¬R i j


theorem paperThirdFromPath {F R B : Graph V} (l : RawLarge R 6 3) (safe : Safe F R B 6 6)
    (all : ∀ a, a ∈ l.p.u → Access B l.p.x a) {a b c : V} (nd : [a,b,c].Nodup)
    (su : [a,b,c] ⊆ l.p.u) (ab : B a b) (bc : B b c) : Nonempty (PaperThird R B) := by
  let p := l.p
  have o : Old F R B := ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩
  have blue := safe.2.2.2.2.2
  have red := safe.2.2.2.2.1
  have sg := o.2.1
  have cr := rawCross o l
  have au : a ∈ p.u ∧ b ∈ p.u ∧ c ∈ p.u := ⟨su (by simp),su (by simp),su (by simp)⟩
  obtain ⟨d,md,df⟩ := fresh (bans := [a,b,c]) p.nu (by simp [p.lu])
  obtain ⟨e,me,ef⟩ := fresh (bans := [a,b,c,d]) p.nu (by simp [p.lu])
  have dis := fun i => (p.mem i).mp
  have miss (t : V) (mt : t ∈ p.u) (nt : t ∉ [a,b,c]) : ∃ w, w ∈ p.x ∧ ¬B w t := by
    apply Classical.byContradiction
    intro no
    have ng : [a,b,c,t].Nodup := by simp [List.nodup_cons] at nd nt ⊢; grind
    apply noSpare p sg cr all blue au.1 au.2.1 au.2.2 mt ng ab bc
    intro w mw; exact Classical.byContradiction (fun no' => no ⟨w,mw,no'⟩)
  obtain ⟨u,mu,ud⟩ := miss d md df
  have ec : e ∉ [a,b,c] := by simp at ef ⊢; grind
  obtain ⟨v,mv,ve⟩ := miss e me ec
  have de : d ≠ e := by simp at ef; grind
  have uv : u ≠ v := by rintro rfl; exact (cr u mu d e md me de).elim ud ve
  have ends := twoCover p.lx mu mv uv
  have common (t : V) (mt : t ∈ [a,b,c]) : ∀ w, w ∈ p.x → B w t := by
    intro w mw; rcases ends w mw with rfl|rfl
    · exact (cr w mu d t md (su mt) (by rintro rfl; exact df mt)).resolve_left ud
    · exact (cr w mv e t me (su mt) (by rintro rfl; exact ec mt)).resolve_left ve
  have inside (i j : V) (mi : i ∈ p.u) (mj : j ∈ p.u) (f : B i j) : i ∈ [a,b,c] ∧ j ∈ [a,b,c] := by
    have single (i j : V) (mi : i ∈ p.u) (mj : j ∈ p.u) (f : B i j) : i ∈ [a,b,c] := by
      apply Classical.byContradiction
      intro out
      have ij : i ≠ j := by rintro rfl; exact sg.1 _ f
      have collide (r s : V) (mr : r ∈ p.u) (ms : s ∈ p.u) (rs : B r s)
          (ri : r ≠ i) (si : s ≠ i) : j=r ∨ j=s := by
        apply Classical.byContradiction
        intro no
        have neq : r ≠ s := by rintro rfl; exact sg.1 _ rs
        have nn : [i,j,r,s].Nodup := by simp [List.nodup_cons]; grind
        exact blue (accessibleFourTwo p sg cr all nn (by intro t ht; simp at ht; grind) f rs)
      have ca := collide a b au.1 au.2.1 ab (by simp at out; grind) (by simp at out; grind)
      have cb := collide b c au.2.1 au.2.2 bc (by simp at out; grind) (by simp at out; grind)
      have jb : j=b := by simp [List.nodup_cons] at nd; grind
      subst j
      have nn : [i,b,a,c].Nodup := by simp [List.nodup_cons] at nd out ⊢; grind
      exact noSpare p sg cr all blue mi au.2.1 au.1 au.2.2 nn f (sg.2 _ _ ab) (common c (by simp))
    exact ⟨single i j mi mj f,single j i mj mi (sg.2 _ _ f)⟩
  have ndU:[d,e,a,b,c].Nodup:=by simp [List.nodup_cons] at nd df ec ⊢;grind
  have suU:[d,e,a,b,c]⊆p.u:=by intro i h;simp only [List.mem_cons] at h;rcases h with rfl|rfl|h;exact md;exact me;exact su (by simpa only [List.mem_cons] using h)
  have U(i:V):i∈[d,e,a,b,c] ↔ i∈p.u:=(permSameLength ndU suU (by simp [p.lu])).mem_iff
  have X(i:V):i∈[u,v] ↔ i∈p.x:=by
    constructor
    · intro h;simp at h;rcases h with rfl|rfl;exact mu;exact mv
    · intro h;simpa using ends _ h
  have good:[u,v,d,e,a,b,c].Nodup:=by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun q=>(p.mem v).mp mv ((U _).mp q),ndU⟩⟩
    intro q;exact (List.mem_cons.mp q).elim uv (fun h=>(p.mem u).mp mu ((U _).mp h))
  have full(i:V):i∈[u,v,d,e,a,b,c]:=by
    by_cases h:i∈p.u;exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((U _).mpr h))
    rcases ends i ((p.mem i).mpr h) with rfl|rfl <;> simp
  have ru:R u d:=(o.2.2.1 _ _ (by rintro rfl;exact dis _ mu md)).resolve_right ud
  have rv:R v e:=(o.2.2.1 _ _ (by rintro rfl;exact dis _ mv me)).resolve_right ve
  refine ⟨⟨u,v,d,e,a,b,c,good,full,?_,?_,fun i j mi mj=>inside i j ((U i).mp mi) ((U j).mp mj),⟨ab,bc⟩,?_⟩⟩
  · intro z mz i mi ri;simp at mz;rcases mz with rfl|rfl
    · exact .inl ⟨rfl,l.one _ mu _ _ ((U i).mp mi) md ri ru⟩
    · exact .inr ⟨rfl,l.one _ mv _ _ ((U i).mp mi) me ri rv⟩
  · intro z mz i mi;have m:=(U i).mp mi;simp at mz;rcases mz with rfl|rfl
    · constructor
      · intro no;exact .inl ⟨rfl,Classical.byContradiction (fun ne=>(cr _ mu i d m md ne).elim no ud)⟩
      · rintro (⟨_,rfl⟩|⟨bad,_⟩)
        · exact ud
        · exact False.elim (uv bad)
    · constructor
      · intro no;exact .inr ⟨rfl,Classical.byContradiction (fun ne=>(cr _ mv i e m me ne).elim no ve)⟩
      · rintro (⟨bad,_⟩|⟨_,rfl⟩)
        · exact False.elim (uv bad.symm)
        · exact ve
  · intro vu i j mi mj rij
    have ij:i≠j:=by rintro rfl;exact o.1.1 _ rij
    have di:R d i:=(o.2.2.1 _ _ (by rintro rfl;exact df mi)).resolve_right (fun t=>df (inside d i md (su mi) t).1)
    have je:R j e:=(o.2.2.1 _ _ (by rintro rfl;exact ec mj)).resolve_right (fun t=>ec (inside j e (su mj) me t).2)
    have nn:[u,d,i,j,e,v].Nodup:=by
      have ui:=dis _ mu;have vi:=dis _ mv;have im:=su mi;have jm:=su mj
      simp [List.nodup_cons] at good ⊢;simp at mi mj;grind
    exact red (closeChain nn rfl (by decide) ⟨ru,di,rij,je,o.1.2 _ _ rv,o.1.2 _ _ vu⟩)

theorem exactSixFromRaw {F R B : Graph V} (l : RawLarge R 6 3) (safe : Safe F R B 6 6) :
    (Nonempty (Large R B 6 3) ∨ Nonempty (PaperThird R B)) := by
  let p := l.p
  have o : Old F R B := ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩
  have cr := rawCross o l
  have blue := safe.2.2.2.2.2
  by_cases inac : ∃ z, z ∈ p.u ∧ ¬Access B p.x z
  · obtain ⟨z,mz,no⟩ := inac
    exact .inl ⟨⟨p,l.one,.inr (typeIIFromBlocked p o.2.1 cr (by decide) (by decide) blue mz no)⟩⟩
  have all (a : V) (ma : a ∈ p.u) : Access B p.x a := Classical.byContradiction (fun no => inac ⟨a,ma,no⟩)
  by_cases path : ∃ a b c, [a,b,c].Nodup ∧ [a,b,c] ⊆ p.u ∧ B a b ∧ B b c
  · obtain ⟨a,b,c,nd,su,ab,bc⟩ := path
    exact .inr (paperThirdFromPath l safe all nd su ab bc)
  have unique (a b c : V) (ma : a ∈ p.u) (mb : b ∈ p.u) (mc : c ∈ p.u) (ab : B a b) (bc : B b c) : a=c := by
    apply Classical.byContradiction
    intro ac
    have nab : a ≠ b := by rintro rfl; exact o.2.1.1 _ ab
    have nbc : b ≠ c := by rintro rfl; exact o.2.1.1 _ bc
    exact path ⟨a,b,c,by simp [nab,nbc,ac],by intro i hi; simp at hi; grind,ab,bc⟩
  have single : ∃ a b, ∀ i j, i ∈ p.u → j ∈ p.u → B i j → Pair a b i j := by
    obtain ⟨z,_,_⟩ := fresh (bans := []) p.nu (by simp [p.lu])
    by_cases ex : ∃ a b, a ∈ p.u ∧ b ∈ p.u ∧ B a b
    · obtain ⟨a,b,ma,mb,e⟩ := ex
      refine ⟨a,b,?_⟩
      intro c d mc md f
      have ab : a ≠ b := by rintro rfl; exact o.2.1.1 _ e
      have cd : c ≠ d := by rintro rfl; exact o.2.1.1 _ f
      by_cases ac : a = c
      · subst c; exact .inl ⟨rfl,(unique b a d mb ma md (o.2.1.2 _ _ e) f).symm⟩
      by_cases ad : a = d
      · subst d; exact .inr ⟨(unique b a c mb ma mc (o.2.1.2 _ _ e) (o.2.1.2 _ _ f)).symm,rfl⟩
      by_cases bc : b = c
      · subst c; exact .inr ⟨rfl,(unique a b d ma mb md e f).symm⟩
      by_cases bd : b = d
      · subst d; exact .inl ⟨(unique a b c ma mb mc e (o.2.1.2 _ _ f)).symm,rfl⟩
      have nn : [a,b,c,d].Nodup := by simp [*]
      exact False.elim (blue (accessibleFourTwo p o.2.1 cr all nn (by intro i hi; simp at hi; grind) e f))
    exact ⟨z,z,fun i j mi mj e => False.elim (ex ⟨i,j,mi,mj,e⟩)⟩
  exact .inl ⟨⟨p,l.one,.inl (typeIFromSingleInside p o safe.2.2.2.2.1 (by decide) l.one single)⟩⟩


#print axioms paperThirdFromPath
#print axioms exactSixFromRaw
end A5
