import A5TestACount
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem rankSingleComponent(H:Host V){G:Graph V}(sg:Simple G){S:List V}(nd:S.Nodup)(pos:0<S.length)
    (su:Supported G S)(co:ConnectedOn G S):graphRank G H.all=S.length-1:=by
  classical
  obtain ⟨a,ma⟩:=List.exists_mem_of_length_pos pos
  let f:=fun x=>if x∈S then a else x
  have inv:Invariant G f:=fun x y e=>by simp [f,(su _ _ e).1,(su _ _ e).2]
  have relation(x:V)(_mx:x∈H.all)(y:V)(_my:y∈H.all):f x=f y ↔ classMap G sg x=classMap G sg y:=by
    constructor
    · intro e;by_cases m:x∈S <;> by_cases n:y∈S
      · exact co _ (classCorrect sg).1 x y m n
      · have z:a=y:=by simpa [f,m,n] using e
        exact False.elim (n (z ▸ ma))
      · have z:x=a:=by simpa [f,m,n] using e
        exact False.elim (m (z.symm ▸ ma))
      · have z:x=y:=by simpa [f,m,n] using e
        exact congrArg _ z
    · intro e;exact (((classCorrect sg).2 _ _).mp e).same inv
  let D:=rest H.all S
  have om(x:V):x∈D ↔ x∉S:=by simp [D,restIff,H.full]
  have nD:D.Nodup:=H.nd.filter _
  have nn:(a::D).Nodup:=List.nodup_cons.mpr ⟨fun z=>(om a).mp z ma,nD⟩
  have eq(x:V):x∈Fib.labels f H.all ↔ x∈a::D:=by
    rw [Fib.labelsMem];constructor
    · rintro ⟨y,_,rfl⟩;by_cases m:y∈S
      · simp [f,m]
      · exact List.mem_cons_of_mem _ (by simpa [f,m] using (om _).mpr m)
    · intro m;rcases List.mem_cons.mp m with rfl|m
      · exact ⟨x,H.full _,by simp [f,ma]⟩
      · exact ⟨x,H.full _,by simp [f,(om x).mp m]⟩
  have cl:(Fib.labels f H.all).length=(a::D).length:=Nat.le_antisymm (size_le (Fib.labelsNodup ..) (fun x m=>(eq x).mp m)) (size_le nn (fun x m=>(eq x).mpr m))
  have cp:classes G H.all=(D.length+1):=by
    simp only [classes,dif_pos sg];exact (imageEq _ f H.all relation).trans cl
  have pack:(S++D).Nodup:=List.pairwise_append.mpr ⟨nd,nD,fun x mx y my e=>(om y).mp my (e ▸ mx)⟩
  have cover:H.all⊆S++D:=by intro x _;by_cases m:x∈S;exact List.mem_append_left _ m;exact List.mem_append_right _ ((om _).mpr m)
  have len: (S++D).length=H.all.length:=Nat.le_antisymm (size_le pack (fun x _=>H.full x)) (size_le H.nd cover)
  rw [List.length_append] at len;rw [graphRank,cp];omega
theorem testABridged(H:Host V){G:Graph V}(sg:Simple G){k:Nat}(hk:1≤k)(t:TestA G k):BridgedR H G k:=by
  obtain ⟨a,b,S,br,nd,le,su,co⟩:=t
  have size:=rankSingleComponent H (simpleDrop sg a b) nd (by omega) su co
  have drop:=bridgeRankDrop H sg br;exact ⟨by omega,a,b,br⟩
#print axioms rankSingleComponent
#print axioms testABridged
end A5.Components
