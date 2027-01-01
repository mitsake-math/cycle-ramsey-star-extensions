import A5ExteriorClique
namespace A5
variable {V : Type} [DecidableEq V]

theorem cliqueMarkPath {G : Graph V} (sg : Simple G) {X : List V} (nd : X.Nodup)
    (cl : ∀x,x∈X → ∀y,y∈X → x≠y → G x y) {x y a b : V}
    (mx : x∈X) (my : y∈X) (ne : x≠y) (xa : G x a) (yb : G y b) :
    ∃w, w.Perm X ∧ Chain G a w b := by
  let l := (X.erase x).erase y
  have my2 : y∈X.erase x := (List.mem_erase_of_ne (Ne.symm ne)).mpr my
  have p : X.Perm (x::y::l) := (List.perm_cons_erase mx).trans ((List.perm_cons_erase my2).cons x)
  have mid : (l++[y]).Perm (y::l) := by simp
  refine ⟨x::(l++[y]),(mid.cons x).trans p.symm,sg.2 _ _ xa,?_⟩
  have chain : Chain G x l y := cliqueChain (p.nodup nd) (fun i j mi mj ij _ => cl _ (p.symm.subset mi) _ (p.symm.subset mj) ij)
  exact chainAdd chain (show Chain G y [] b from yb)

theorem noCliqueRectangle {H : Host V} {G : Graph V} {k : Nat} (c : Cycle G (2*k))
    (sg : Simple G) (hk : 3≤k) (maxi : MaxCycleAt G (2*k)) (f : RimOutside H c)
    (cl : ∀x,x∈f.X → ∀y,y∈f.X → x≠y → G x y) {x y a b : V}
    (mx : x∈f.X) (my : y∈f.X) (ne : x≠y) (ma : a∈c.s) (mb : b∈c.s) (ab : a≠b)
    (xa : G x a) (yb : G y b) : False := by
  have stop {v w t u : V} (mv : v∈f.X) (mw : w∈f.X) (vw : v≠w) (mt : t∈c.s)
      (vt : G v t) (wu : G w u) (i : Nat) (lo : 1≤i) (hi : i≤k) (eq : iterateStep c.next t i=u) : False := by
    obtain ⟨det,p,ch⟩:=cliqueMarkPath sg f.nd cl mv mw vw vt wu
    have l := p.length_eq.trans f.len
    have z:=replaceArc c mt lo (by omega) det (p.symm.nodup f.nd)
      (fun t m => (f.outside t).mp (p.subset m)) (eq.symm▸ch) (by omega)
    exact maxi _ (by omega) z
  obtain ⟨ret,_,enum⟩:=cycleTrace c ma
  obtain ⟨i,mi,eq⟩:=List.mem_map.mp ((enum _).mp mb)
  have lt:=List.mem_range.mp mi
  have lo : 1≤i := by cases i with | zero => exact (ab eq).elim | succ _ => omega
  by_cases hi : i≤k
  · exact stop mx my ne ma xa yb i lo hi eq
  · apply stop my mx (Ne.symm ne) mb yb xa (2*k-i) (by omega) (by omega)
    rw [←eq,iterateAdd,show i+(2*k-i)=2*k by omega];exact ret

theorem eliminateExteriorClique {H : Host V} {G : Graph V} {k : Nat} (c : Cycle G (2*k))
    (sg : Simple G) (hk : 3≤k) (sz : H.all.length=3*k+1) (maxi : MaxCycleAt G (2*k))
    (high : ∀x y,G x y → H.all.length≤degOn G x H.all+degOn G y H.all+1)
    (f : RimOutside H c) (cl : ∀x,x∈f.X → ∀y,y∈f.X → x≠y → G x y) : False := by
  have l:=f.len
  have cap (v : V) (m : v∈f.X) : degOn G v f.X≤k := by
    have z:=degreeAvoidList G v f.nd (E:=[v]) (by simp) (by simpa using m) (by intro a h;simp at h;subst a;exact sg.1 _)
    simp at z;omega
  have de (i : V) : degOn G i H.all=degOn G i c.s+degOn G i f.X := (degPerm G i f.perm).symm.trans (degreeAppend ..)
  have lower (x y : V) (mx : x∈f.X) (my : y∈f.X) (ne : x≠y) : k≤degOn G x c.s+degOn G y c.s := by
    have h:=high _ _ (cl _ mx _ my ne);rw [de x,de y,sz] at h;have := cap x mx;have :=cap y my;omega
  have big : ∃x,x∈f.X ∧ 2≤degOn G x c.s := by
    obtain ⟨z,inj,atX⟩:=freshSlots f.X [] f.nd 2 (by simp;omega)
    have h:=lower (z 0) (z 1) (atX _).1 (atX _).1 (fun eq => (by decide : (0:Fin 2)≠1) (inj _ _ eq))
    by_cases g : 2≤degOn G (z 0) c.s
    · exact ⟨_,(atX 0).1,g⟩
    · exact ⟨_,(atX 1).1,by omega⟩
  obtain ⟨x,mx,nx⟩:=big
  have zero (y : V) (my : y∈f.X) (ne : y≠x) : degOn G y c.s=0 := by
    change (c.s.filter (flagEdge G y)).length=0
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro b mb
    by_cases yb : G y b
    · obtain ⟨a,ma,ab⟩:=fresh (u:=c.s.filter (flagEdge G x)) (bans:=[b])
        (c.nd.filter _) (by simpa [degOn] using nx)
      exact (noCliqueRectangle c sg hk maxi f cl mx my (Ne.symm ne) (List.mem_filter.mp ma).1 mb
        (fun eq => ab (by simp [eq])) ((flagEdge_iff ..).mp (List.mem_filter.mp ma).2) yb).elim
    · simpa [flagEdge] using yb
  obtain ⟨u,inj,mu⟩:=freshSlots f.X [x] f.nd 2 (by simp;omega)
  have z:=lower _ _ (mu 0).1 (mu 1).1 (fun eq => (by decide : (0:Fin 2)≠1) (inj _ _ eq))
  have j (i : Fin 2) : degOn G (u i) c.s=0 := zero _ (mu i).1 (fun eq => (mu i).2 (by simp [eq]))
  rw [j,j] at z;omega
#print axioms eliminateExteriorClique
end A5

