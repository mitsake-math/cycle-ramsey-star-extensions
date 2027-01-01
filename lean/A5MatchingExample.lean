import A5MatchingUpper
namespace A5
namespace Fib
/-- j disjoint edges on [0,2j), one c-clique directly after them,
and isolated vertices beyond the clique. -/
def Example (c j x y:Nat):Prop := x≠y ∧
   ((x<2*j ∧ y<2*j ∧ x/2=y/2) ∨ (2*j≤x ∧ x<2*j+c ∧ 2*j≤y ∧ y<2*j+c))
theorem exampleSimple (c j:Nat):Simple (Example c j):=by
  refine ⟨fun _ e=>e.1 rfl,?_⟩;rintro x y ⟨ne,⟨a,b,k⟩|⟨a,b,s,t⟩⟩
  · exact ⟨Ne.symm ne,.inl ⟨b,a,k.symm⟩⟩
  · exact ⟨Ne.symm ne,.inr ⟨s,t,a,b⟩⟩

theorem degreeNoEdges {V:Type} {G:Graph V} (x:V) (l:List V) (no:∀t,t∈l → ¬G x t) :
    degOn G x l=0:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [degCons,ih (fun t m=>no t (by simp [m]))];simp [flagEdge,no a (by simp)]
theorem countDisjointParts {V:Type} {G:Graph V} (A B:List V) (no:∀x,x∈A → ∀y,y∈B → ¬G x y) :
    edgeCount G (A++B)=edgeCount G A+edgeCount G B:=by
  rw [edgesAppend,sumCong A (g:=fun _=>0) (fun i mi=>degreeNoEdges i B (no i mi)),sumZero,Nat.add_zero]

theorem countClique {V:Type} {G:Graph V} {l:List V} (nd:l.Nodup) (cl:IsCliqueOn G l) :
    edgeCount G l=pairsN l.length :=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    obtain ⟨fr,nd⟩:=List.nodup_cons.mp nd
    have deg:degOn G a l=l.length:=by
      unfold degOn;rw [List.filter_eq_self.mpr];intro t mt
      exact (flagEdge_iff ..).mpr (cl a t (by simp) (by simp [mt]) (fun h=>fr (h ▸ mt)))
    change degOn G a l+edgeCount G l=l.length+pairsN l.length
    rw [deg,ih nd (fun x y mx my=>cl x y (by simp [mx]) (by simp [my]))]

theorem exampleEdgeCount (c j r:Nat):
    edgeCount (Example c j) (List.range (2*j+c+r))=pairsN c+j :=by
  induction j with
  | zero=>
    have eq:List.range (2*0+c+r)=List.range c++(List.range r).map (fun t=>c+t):=by
      simp only [Nat.mul_zero,Nat.zero_add];rw [List.range_add]
    rw [eq,countDisjointParts]
    · have h1:=countClique (G:=Example c 0) (List.nodup_range (n:=c)) (fun i j mi mj ne=>⟨ne,.inr ⟨by omega,by simpa using List.mem_range.mp mi,by omega,by simpa using List.mem_range.mp mj⟩⟩)
      have h2:=emptyEdgeCount (G:=Example c 0) (U:=(List.range r).map (fun t=>c+t)) (by
        intro x mx y _ e;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mx;unfold Example at e;omega)
      rw [h1,h2,List.length_range]
    · intro x _ y my e;obtain ⟨i,_,rfl⟩:=List.mem_map.mp my;unfold Example at e;omega
  | succ j ih=>
    let m:=2*j+c+r
    have eq:List.range (2*(j+1)+c+r)=[0,1]++(List.range m).map (fun t=>2+t):=by
      rw [show 2*(j+1)+c+r=2+m by dsimp [m];omega,List.range_add];rfl
    have sh (x y:Nat):Example c (j+1) (2+x) (2+y) ↔ Example c j x y:=by unfold Example;omega
    rw [eq,countDisjointParts]
    · have h1:edgeCount (Example c (j+1)) [0,1]=1:=by
        change degOn (Example c (j+1)) 0 [1]+0=1
        rw [degCons];have ea:Example c (j+1) 0 1:=by unfold Example;omega
        simp [flagEdge,ea]
      rw [h1,countEdgeMap (G:=Example c j) _ sh,ih];omega
    · intro x mx y my e;obtain ⟨i,_,rfl⟩:=List.mem_map.mp my
      simp at mx;unfold Example at e;omega
#print axioms exampleEdgeCount
end Fib
end A5


