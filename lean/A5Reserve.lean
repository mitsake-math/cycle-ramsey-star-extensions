import A5LongRaw
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]

/-- Keep the better gap (t,y) unused until after all other fillers.
The triangle is traversed from t to z. z=y is handled separately for m=2. -/
theorem reserveTriangle {G : Graph V} (sg : Simple G) {u X : List V} {D : Nat}
    (nu : u.Nodup) (nx : X.Nodup) (dis : ∀ i, i∈X → i∉u) (gap : Gaps G u X D)
    {t y z a b c : V} (mt : t∈X) (my : y∈X) (mz : z∈X) (ty : t≠y) (tz : t≠z)
    (caseZ : (z=y ∧ X.length=2) ∨ z≠y) (ins : [a,b,c].Nodup) (su : [a,b,c]⊆u)
    (ta : G t a) (ab : G a b) (bc : G b c) (zc : G z c)
    (room : X.length+1+D ≤ u.length) (good : List V) (ng : good.Nodup)
    (gs : X.length-1≤good.length) (admitFill : ∀ j, j∈good → j∈u ∧ j∉[a,b,c] ∧ G y j ∧ G j t) :
    Nonempty (Cycle G (2*X.length+2)) := by
  have ma := su (show a∈[a,b,c] by simp); have mb := su (show b∈[a,b,c] by simp); have mc := su (show c∈[a,b,c] by simp)
  have ot := dis t mt; have oy := dis y my; have oz := dis z mz
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at ins
  rcases caseZ with ⟨rfl,l2⟩|zy
  · obtain ⟨f,mf,_⟩ := fresh (bans := []) ng (by simp; omega)
    obtain ⟨fu,fd,yf,ft⟩ := admitFill f mf
    simp only [List.mem_cons,List.not_mem_nil,not_or] at fd
    have nn : [z,f,t,a,b,c].Nodup := by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or]; grind
    exact closeChain nn (by simp; omega) (by omega) ⟨yf,ft,ta,ab,bc,sg.2 _ _ zc⟩
  obtain ⟨rest,nr,lr,ss⟩ := interiors (nx.erase t)
    (a:=z) (b:=y) (nx.mem_erase_iff.mpr ⟨Ne.symm tz,mz⟩) (nx.mem_erase_iff.mpr ⟨Ne.symm ty,my⟩) zy
  have er := List.length_erase_of_mem mt
  have sub : z::y::rest ⊆ X := fun _ m => List.mem_of_mem_erase (ss m)
  obtain ⟨w,hw,nw,lw,sw,slots,ls,st⟩ := weaveTrack gap nu dis nr sub [a,b,c] (by simp; omega)
  obtain ⟨f,mf,fs⟩ := fresh (bans := slots) ng (by omega)
  obtain ⟨fu,fd,yf,ft⟩ := admitFill f mf
  have rest' (i : V) (mi : i∈rest) : i∈X ∧ i≠t := by
    have h := nx.mem_erase_iff.mp (ss (show i∈z::y::rest by simp [mi])); exact ⟨h.2,h.1⟩
  have nof : f∉w := by
    intro h; rcases st f h with m|m; exact dis f (rest' f m).1 fu; exact fs m
  have avoid (i : V) (hi : i∈w) : i≠t ∧ i≠z ∧ i≠y ∧ i≠a ∧ i≠b ∧ i≠c := by
    rcases sw i hi with h|⟨h,h'⟩
    · obtain ⟨mi,ne⟩ := rest' i h; have o := dis i mi
      simp only [List.nodup_cons,List.mem_cons,not_or] at nr; grind
    · simp at h'; grind
  simp only [List.mem_cons,List.not_mem_nil,not_or] at fd
  have nn : (y::f::t::a::b::c::z::w).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]; repeat' constructor <;> grind
  exact closeChain nn (by simp; omega) (by omega) ⟨yf,ft,ta,ab,bc,sg.2 _ _ zc,hw⟩
#print axioms reserveTriangle
end A5

