import A5TouchSingleton
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]
/-- Close a seven-node segment through three exterior vertices. The return
route needs m-2 fillers from an m-node universal pool; only two of the
segment's inner vertices lie in that pool. -/
theorem twinTail {G : Graph V} (sg : Simple G) {X U : List V} {m : Nat} (nx : X.Nodup) (nu : U.Nodup)
    (lx : X.length=m) (lu : U.length=m) (dis : ∀ t,t∈X → t∉U)
    (cross : ∀ t,t∈X → ∀ z,z∈U → G t z)
    {x y z i a j b : V} (nout : [x,y,z].Nodup) (sout : [x,y,z]⊆X)
    (nin : [i,a,j,b].Nodup) (inside : ∀ t,t∈[i,a,j,b] → t∉X)
    (ao : a∉U) (bo : b∉U) (xi : G x i) (ia : G i a) (ay : G a y)
    (yj : G y j) (jb : G j b) (bz : G b z) : Nonempty (Cycle G (2*m+2)) := by
  have mx := sout (show x∈[x,y,z] by simp)
  have my := sout (show y∈[x,y,z] by simp)
  have mz := sout (show z∈[x,y,z] by simp)
  have xy : x≠y := by simp at nout;grind
  have xz : x≠z := by simp at nout;grind
  have zy : z≠y := by simp at nout;grind
  obtain ⟨xs,ns,sz,sub⟩ := interiors (nx.erase y) (a:=z) (b:=x)
    (nx.mem_erase_iff.mpr ⟨zy,mz⟩) (nx.mem_erase_iff.mpr ⟨xy,mx⟩) (Ne.symm xz)
  have su : (z::x::xs)⊆X := fun _ h => List.mem_of_mem_erase (sub h)
  have le := List.length_erase_of_mem my
  have gap : Gaps G U X 0 := by
    intro a b ma mb _;exact ⟨[],by simp,fun t mt _ => ⟨cross a ma t mt,sg.2 _ _ (cross b mb t mt)⟩⟩
  obtain ⟨w,path,nw,lw,sw⟩ := weave gap nu dis ns su [i,j] (by simp;omega)
  have avoided (t : V) (rr : t∉xs) (nr : t∉U ∨ t=i ∨ t=j) : t∉w := by
    intro mt;rcases sw t mt with f|⟨mu,out⟩;exact rr f
    rcases nr with o|rfl|rfl;exact o mu;exact out (by simp);exact out (by simp)
  have old (t : V) (mt : t∈[i,a,j,b]) : t∉xs := fun m => inside t mt (su (by simp [m]))
  have zw := avoided z (by simp at ns;grind) (.inl (dis z mz))
  have xw := avoided x (by simp at ns;grind) (.inl (dis x mx))
  have yw := avoided y (fun m => nx.not_mem_erase (sub (by simp [m]))) (.inl (dis y my))
  have iw := avoided i (old i (by simp)) (.inr (.inl rfl))
  have jw := avoided j (old j (by simp)) (.inr (.inr rfl))
  have aw := avoided a (old a (by simp)) (.inl ao)
  have bw := avoided b (old b (by simp)) (.inl bo)
  have ii := inside i (by simp); have ai := inside a (by simp); have ji := inside j (by simp); have bi := inside b (by simp)
  have nn : (x::i::a::y::j::b::z::w).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or,List.not_mem_nil] at nout nin ⊢;repeat' constructor <;> grind
  exact closeChain nn (by simp;omega) (by omega) ⟨xi,ia,ay,yj,jb,bz,path⟩
#print axioms twinTail
end A5
