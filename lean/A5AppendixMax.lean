import A5AppendixFive
import A5AppendixPentagon
namespace A5.App
variable {V:Type} [DecidableEq V]
def optionHost (H:Host V):Host (Option V) where
  all:=none::H.all.map some
  nd:=List.nodup_cons.mpr ⟨by simp,List.pairwise_map.mpr (H.nd.imp (fun n e=>n (Option.some.inj e)))⟩
  full:=by intro x;cases x with | none=>simp | some v=>simp [H.full]
theorem fiveStarUpper (H:Host V) {n:Nat} (eq:H.all.length=5) (hn:3≤n)
    (ram:∀G:Graph (Option V),Simple G → Mono G (ComplementGraph G) n)
    {t:Nat} (act:Attains (fun (_ _:V)=>False) n n t) : t≤4:=by
  classical
  obtain ⟨R,B,r,b,sr,_sb,co,_wi,nd,len,nr,nb⟩:=act
  have le:=size_le nd (w:=H.all) (fun v _=>H.full v)
  by_cases big:t≥5
  · have same:(r++b).Perm H.all:=permSameLength nd (fun v _=>H.full v) (by omega)
    let G:=adjoin R r
    have sg:Simple G:=by
      constructor
      · intro x;cases x with | none=>exact id | some a=>exact sr.1 a
      · intro x y h;cases x <;> cases y <;> first | exact h | exact sr.2 _ _ h
    rcases ram G sg with cr|cb
    · exact False.elim (nr cr)
    · apply False.elim;apply nb;obtain ⟨c⟩:=cb
      apply mapSimpleCycle id (fun _ _ e=>e) _ hn c
      intro x y e;cases x with
      | none=>
        cases y with
        | none=>exact e.1 rfl
        | some a=>exact (List.mem_append.mp (same.mem_iff.mpr (H.full a))).resolve_left e.2
      | some a=>
        cases y with
        | none=>exact (List.mem_append.mp (same.mem_iff.mpr (H.full a))).resolve_left e.2
        | some b=>exact (co a b (fun h=>e.1 (congrArg some h))).resolve_left e.2
  · omega
theorem pentagonMaximum3:Maximum (fun (_ _:Fin 5)=>False) 3 3 4:=by
  refine ⟨pentAttains3,fun t a=>fiveStarUpper (finiteHost 5) List.length_finRange (by decide) ?_ a⟩
  intro G sg;exact ordinaryTriangleUpper (optionHost (finiteHost 5)) G sg (by decide)
theorem pentagonMaximum4:Maximum (fun (_ _:Fin 5)=>False) 4 4 4:=by
  refine ⟨pentAttains4,fun t a=>fiveStarUpper (finiteHost 5) List.length_finRange (by decide) ?_ a⟩
  intro G sg;exact ordinaryFourRamsey (optionHost (finiteHost 5)) G sg (by decide)
theorem pentagonRamsey3 : OrdinaryCritical 3 3 5 :=ordinaryCriticalOfStar (by decide) (by decide) (by decide) pentagonMaximum3
theorem pentagonRamsey4 : OrdinaryCritical 4 4 5 :=ordinaryCriticalOfStar (by decide) (by decide) (by decide) pentagonMaximum4
#print axioms pentagonRamsey3
#print axioms pentagonRamsey4
end A5.App

