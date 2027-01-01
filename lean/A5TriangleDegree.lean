import A5BrandtInduction
namespace A5
set_option grind.warning false
variable {V :Type} [DecidableEq V] {G:Graph V}
def NoTriangleOn (G:Graph V) (U:List V):=∀x,x∈U → ∀i,i∈U → ∀j,j∈U → G x i → G x j → ¬G i j
theorem noTriangleOfNoCycle (sg:Simple G) {U:List V} (no:¬Nonempty (Cycle (OnSet G U) 3)) :
    NoTriangleOn G U :=by
  intro x mx i mi j mj xi xj ij
  have ne (a b:V) (e:G a b) : a≠b:=fun h=>sg.1 b (h ▸ e)
  apply no;apply closeChain (a:=x) (l:=[i,j]) _ rfl (by simp)
  · exact ⟨⟨mx,mi,xi⟩,⟨mi,mj,ij⟩,⟨mj,mx,sg.2 _ _ xj⟩⟩
  · simp [ne _ _ xi,ne _ _ xj,ne _ _ ij]

theorem triangleFreeLow {U:List V} (nu:U.Nodup) (no:NoTriangleOn G U) (non:¬BipartiteOn (OnSet G U)) :
    ∃v,v∈U ∧ 2*degOn G v U<U.length :=by
  classical
  have ex : ∃x y, OnSet G U x y:=by
    apply Classical.byContradiction;intro none
    exact non ⟨fun _=>false,fun i j e=>False.elim (none ⟨i,j,e⟩)⟩
  obtain ⟨x,y,mx,my,xy⟩:=ex
  let S (v:V):=U.filter (flagEdge G v)
  have mem (v i:V) : i∈S v ↔ i∈U ∧ G v i:=by simp [S,flagEdge]
  have ind (v:V) (mv:v∈U) : IndependentOn G (S v):=by
    intro a ma b mb;obtain ⟨au,va⟩:=(mem v a).mp ma;obtain ⟨bu,vb⟩:=(mem v b).mp mb
    exact no v mv a au b bu va vb
  apply Classical.byContradiction;intro fail
  have high (v:V) (m:v∈U) : U.length≤2*(S v).length :=by
    change U.length≤2*degOn G v U;exact Nat.le_of_not_lt (fun lt=>fail ⟨v,m,lt⟩)
  have dis (i:V) (a:i∈S x) (b:i∈S y):False :=by
    obtain ⟨iw,xi⟩:=(mem x i).mp a;obtain ⟨_,yi⟩:=(mem y i).mp b
    exact no x mx y my i iw xy xi yi
  have ns:((S x)++(S y)).Nodup:=List.pairwise_append.mpr ⟨nu.filter _,nu.filter _,fun i mi j mj e=>dis _ mi (e ▸ mj)⟩
  have sub:(S x)++(S y)⊆U:=by
    intro i m;rcases List.mem_append.mp m with m|m;exact ((mem x i).mp m).1;exact ((mem y i).mp m).1
  have sz:=size_le ns sub;rw [List.length_append] at sz
  have hx:=high x mx;have hy:=high y my
  have cover:=fullBySize ns nu sub (by rw [List.length_append];omega)
  apply non;refine ⟨fun i=>decide (i∈S x),?_⟩
  intro i j e same
  by_cases ii:i∈S x
  · have jj : j∈S x:=by simpa [ii] using same
    exact ind x mx i ii j jj e.2.2
  · have jj : j∉S x:=by simpa [ii] using same
    exact ind y my i ((List.mem_append.mp (cover _ e.1)).resolve_left ii) j ((List.mem_append.mp (cover _ e.2.1)).resolve_left jj) e.2.2

theorem deficitFromTriangleFree {A B U:List V} (na:A.Nodup) (nb:B.Nodup) (sa:A⊆U) (sb:B⊆U)
    {u a b:V} (mu:u∈U) (ma:a∈A) (mb:b∈B) (ua:G u a) (ub:G u b) (no:NoTriangleOn G U):
    degOn G u A+degOn G u B≤missed G A B+1 :=by
  let X:=A.filter (flagEdge G u);let Y:=B.filter (flagEdge G u)
  have nx:X.Nodup:=na.filter _;have ny:Y.Nodup:=nb.filter _
  have xa:a∈X:=List.mem_filter.mpr ⟨ma,(flagEdge_iff ..).mpr ua⟩
  have yb:b∈Y:=List.mem_filter.mpr ⟨mb,(flagEdge_iff ..).mpr ub⟩
  have gap (i:V) (mi:i∈X) (j:V) (mj:j∈Y) : ¬G i j:=
    no u mu i (sa (List.mem_filter.mp mi).1) j (sb (List.mem_filter.mp mj).1)
      ((flagEdge_iff ..).mp (List.mem_filter.mp mi).2) ((flagEdge_iff ..).mp (List.mem_filter.mp mj).2)
  have ya:Y.length≤degOn (fun i j=>¬G i j) a B:=size_le ny (fun j mj=>List.mem_filter.mpr
      ⟨(List.mem_filter.mp mj).1,(flagEdge_iff ..).mpr (gap _ xa _ mj)⟩)
  have rem:=positiveSum (X.erase a) (fun i=>degOn (fun i j=>¬G i j) i B) (fun i mi=>missingPositive mb (gap _ (List.mem_of_mem_erase mi) b yb))
  change (X.erase a).length≤missed G (X.erase a) B at rem
  have erase:=missedErase (G:=G) X B a xa
  have mono:=missedMonotoneRows (G:=G) (B:=B) nx (show X⊆A from fun _ m=>(List.mem_filter.mp m).1)
  have l:=List.length_erase_of_mem xa;have xp:=List.length_pos_of_mem xa
  change X.length+Y.length≤_;omega
#print axioms triangleFreeLow
end A5


