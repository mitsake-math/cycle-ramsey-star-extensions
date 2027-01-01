import A5QuadrilateralTemplate
namespace A5.Quad
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem simpAdjoin {G:Graph V}(sg:Simple G)(l:List V):Simple (adjoin G l):=by
  constructor
  · intro a;cases a <;> first | exact id | exact sg.1 _
  · intro a b h;cases a <;> cases b <;> first | exact h | exact sg.2 _ _ h

theorem degreeAdjoin (G:Graph V)(l W:List V)(v:V):degOn (adjoin G l) (some v) (W.map some)=degOn G v W:=by
  induction W with
  | nil=>rfl
  | cons x W ih=>simp only [List.map_cons,degCons,ih];rfl

theorem oreForbidden {G:Graph V}(sg:Simple G){W:List V}(nd:W.Nodup)(big:3≤W.length+1)
    (ore:∀i j,i∈W → j∈W → i≠j → ¬G i j → W.length+1≤degOn G i W+degOn G j W)
    {a b:V}(ma:a∈W)(mb:b∈W)(ab:a≠b): Forbidden G (W.length+1) a b:=by
  classical
  let D:=adjoin G [a,b]
  let T:=W.map some
  let U:List (Option V):=none::T
  have nu:U.Nodup:=List.nodup_cons.mpr ⟨by simp [T],mapDistinct (fun _ _ e=>Option.some.inj e) nd⟩
  have eq:U.length=W.length+1:=by simp [U,T]
  apply Classical.byContradiction;intro no
  have nol:NoLarge D U U.length:=by
    rintro L lo ⟨c⟩;have up:=size_le c.nd (w:=U) (fun i m=>(c.edge _ m).1);rw [c.len] at up
    have e:L=W.length+1:=by omega
    subst L;exact no (weakenCycle c (fun _ _ h=>h.2.2))
  obtain ⟨K,sk,sub,ban,sat⟩:=maximalLowDegreeList U nu (simpAdjoin sg [a,b]) (by omega) nol
  have on (x:V)(m:x∈W):some x∈U:=by simp [U,T,m]
  have deg (i:V) : degOn G i W≤degOn K (some i) U:=by
    have orig:degOn D (some i) U≤degOn K (some i) U:=degreeMono sub (some i) U
    have jump:degOn D (some i) U=(if flagEdge D (some i) none then 1 else 0)+degOn G i W:=by rw [degCons];exact congrArg (_ + ·) (degreeAdjoin G [a,b] W i)
    omega
  have cli:IsCliqueOn (OnSet K U) T:=by
    intro i j mi mj ne;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp mi;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp mj
    refine ⟨on x hx,on y hy,?_⟩;apply Classical.byContradiction;intro miss
    have g:¬G x y:=fun e=>miss (sub _ _ e)
    have d:=ore x y hx hy (fun q=>ne (congrArg some q)) g
    have cut:=sat _ _ (on x hx) (on y hy) ne miss;have dx:=deg x;have dy:=deg y;omega
  have eA:OnSet K U none (some a):=⟨by simp [U],on _ ma,sub _ _ (by simp [D,adjoin])⟩
  have eB:OnSet K U none (some b):=⟨by simp [U],on _ mb,sub _ _ (by simp [D,adjoin])⟩
  exact ban _ (Nat.le_refl _) (forkCliqueCycle (simpleOnSet sk U) (List.nodup_cons.mp nu).2 cli (by simp [T])
    (by simp [T,ma]) (by simp [T,mb]) (fun h=>ab (Option.some.inj h)) eA eB (by omega) (by simp [U]))
#print axioms oreForbidden
end A5.Quad
