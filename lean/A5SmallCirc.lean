import A5BrandtOnly
import A5FourRamCert
import A5SevenCircCert
namespace A5
variable {V : Type} [DecidableEq V]
set_option grind.warning false
set_option maxHeartbeats 1500000

theorem ordinaryFourRamsey (H : Host V) (G : Graph V) (sg : Simple G) (cap : 6≤H.all.length) :
    Mono G (ComplementGraph G) 4 := by
  apply Classical.byContradiction;intro no
  let u:=entry H.all cap
  have inj:=entryInj H.nd cap
  let p : FourRam.P:=fun i j=>G (u i) (u j)
  have iff (i j : FourRam.I) : FourRam.undir p i j ↔ G (u i) (u j) := by
    unfold FourRam.undir;split;exact Iff.rfl;exact ⟨sg.2 _ _,sg.2 _ _⟩
  have blue (i j : FourRam.I) (ne : i≠j) (z : ¬FourRam.undir p i j) : ComplementGraph G (u i) (u j) :=
    ⟨fun e=>ne (inj _ _ e),fun e=>z ((iff _ _).mpr e)⟩
  apply FourRam.impossible (p:=p);constructor
  · intro a b c d nd
    have mapped : ([a,b,c,d].map u).Nodup := List.pairwise_map.mpr (nd.imp (fun ne e => ne (inj _ _ e)))
    constructor
    · intro hda hab hbc hcd
      have c : Nonempty (Cycle G 4) := closeChain (a:=u a) (l:=[u b,u c,u d]) mapped rfl (by decide)
        ⟨((iff _ _).mp hab),((iff _ _).mp hbc),((iff _ _).mp hcd),((iff _ _).mp hda)⟩
      exact no (.inl c)
    · intro hda hab hbc hcd
      have c : Nonempty (Cycle (ComplementGraph G) 4) := closeChain (a:=u a) (l:=[u b,u c,u d]) mapped rfl (by decide)
        ⟨(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hab),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hbc),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hcd),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hda)⟩
      exact no (.inr c)
#print axioms ordinaryFourRamsey

theorem sevenCircumference (H : Host V) (G : Graph V) (sg : Simple G) (cap : 7≤H.all.length) :
    ∃L,5≤L ∧ Mono G (ComplementGraph G) L := by
  apply Classical.byContradiction;intro no
  let u:=entry H.all cap
  have inj:=entryInj H.nd cap
  let p : SevenCirc.P:=fun i j=>G (u i) (u j)
  have iff (i j : SevenCirc.I) : SevenCirc.undir p i j ↔ G (u i) (u j) := by
    unfold SevenCirc.undir;split;exact Iff.rfl;exact ⟨sg.2 _ _,sg.2 _ _⟩
  have blue (i j : SevenCirc.I) (ne : i≠j) (z : ¬SevenCirc.undir p i j) : ComplementGraph G (u i) (u j) :=
    ⟨fun e=>ne (inj _ _ e),fun e=>z ((iff _ _).mpr e)⟩
  apply SevenCirc.impossible (p:=p);constructor
  · intro a b c d e nd
    have mapped : ([a,b,c,d,e].map u).Nodup := List.pairwise_map.mpr (nd.imp (fun ne e => ne (inj _ _ e)))
    constructor
    · intro hea hab hbc hcd hde
      have c : Nonempty (Cycle G 5) := closeChain (a:=u a) (l:=[u b,u c,u d,u e]) mapped rfl (by decide)
        ⟨((iff _ _).mp hab),((iff _ _).mp hbc),((iff _ _).mp hcd),((iff _ _).mp hde),((iff _ _).mp hea)⟩
      exact no ⟨5,by decide,.inl c⟩
    · intro hea hab hbc hcd hde
      have c : Nonempty (Cycle (ComplementGraph G) 5) := closeChain (a:=u a) (l:=[u b,u c,u d,u e]) mapped rfl (by decide)
        ⟨(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hab),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hbc),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hcd),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hde),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hea)⟩
      exact no ⟨5,by decide,.inr c⟩
  · intro a b c d e f nd
    have mapped : ([a,b,c,d,e,f].map u).Nodup := List.pairwise_map.mpr (nd.imp (fun ne e => ne (inj _ _ e)))
    constructor
    · intro hfa hab hbc hcd hde hef
      have c : Nonempty (Cycle G 6) := closeChain (a:=u a) (l:=[u b,u c,u d,u e,u f]) mapped rfl (by decide)
        ⟨((iff _ _).mp hab),((iff _ _).mp hbc),((iff _ _).mp hcd),((iff _ _).mp hde),((iff _ _).mp hef),((iff _ _).mp hfa)⟩
      exact no ⟨6,by decide,.inl c⟩
    · intro hfa hab hbc hcd hde hef
      have c : Nonempty (Cycle (ComplementGraph G) 6) := closeChain (a:=u a) (l:=[u b,u c,u d,u e,u f]) mapped rfl (by decide)
        ⟨(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hab),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hbc),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hcd),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hde),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hef),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hfa)⟩
      exact no ⟨6,by decide,.inr c⟩
  · intro a b c d e f g nd
    have mapped : ([a,b,c,d,e,f,g].map u).Nodup := List.pairwise_map.mpr (nd.imp (fun ne e => ne (inj _ _ e)))
    constructor
    · intro hga hab hbc hcd hde hef hfg
      have c : Nonempty (Cycle G 7) := closeChain (a:=u a) (l:=[u b,u c,u d,u e,u f,u g]) mapped rfl (by decide)
        ⟨((iff _ _).mp hab),((iff _ _).mp hbc),((iff _ _).mp hcd),((iff _ _).mp hde),((iff _ _).mp hef),((iff _ _).mp hfg),((iff _ _).mp hga)⟩
      exact no ⟨7,by decide,.inl c⟩
    · intro hga hab hbc hcd hde hef hfg
      have c : Nonempty (Cycle (ComplementGraph G) 7) := closeChain (a:=u a) (l:=[u b,u c,u d,u e,u f,u g]) mapped rfl (by decide)
        ⟨(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hab),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hbc),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hcd),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hde),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hef),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hfg),(blue _ _ (by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd;grind) hga)⟩
      exact no ⟨7,by decide,.inr c⟩
#print axioms sevenCircumference
end A5

