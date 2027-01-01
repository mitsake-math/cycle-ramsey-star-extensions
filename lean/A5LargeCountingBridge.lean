import A5SmallBlue
import A5PartitionUniqueness
namespace A5.Components
variable {V:Type} [DecidableEq V]
def oneCross {q m:Nat}(p:Split V q m)(R:Graph V):Prop:=∀x,x∈p.x→∀i j,i∈p.u→j∈p.u→R x i→R x j→i=j
def largeHere {q m:Nat}(p:Split V q m)(R B:Graph V):Prop:=oneCross p R ∧ (TypeI R B p ∨ TypeII B p)
theorem fullLargeIff {q m:Nat}(p:Split V q m)(x0:V)(t:Tmpl (p.u++p.x)):
    fullAllowed p.u p.x t ↔ largeHere p t.red t.blue:=by
  classical
  let r:=p.u;let u:=p.x
  have left(z:V)(_mz:z∈r): (degOn t.blue z (r.erase z)≤1) ↔ (∃s,∀i,i∈r→t.blue z i→i=s):=by
    rw [smallDegree x0 _ (p.nu.erase z)]
    constructor
    · rintro ⟨s,h⟩;refine ⟨s,?_⟩;intro i mi zi;have ne:i≠z:=fun e=>t.sb.1 z (e ▸ zi);exact h i ((List.mem_erase_of_ne ne).mpr mi) zi
    · rintro ⟨s,h⟩;exact ⟨s,fun i mi e=>h i (List.mem_of_mem_erase mi) e⟩
  have right(z:V)(_mz:z∈r): (edgeCount t.blue (r.erase z)≤1) ↔ (∃a b,∀i j,i∈r→j∈r→i≠z→j≠z→t.blue i j→Pair a b i j):=by
    rw [smallEdges x0 _ (p.nu.erase z) _ t.sb]
    constructor
    · rintro ⟨a,b,h⟩;exact ⟨a,b,fun i j mi mj ni nj e=>h i j ((List.mem_erase_of_ne ni).mpr mi) ((List.mem_erase_of_ne nj).mpr mj) e⟩
    · rintro ⟨a,b,h⟩;refine ⟨a,b,?_⟩;intro i j mi mj e
      exact h i j (List.mem_of_mem_erase mi) (List.mem_of_mem_erase mj) (fun s=>p.nu.not_mem_erase (s ▸ mi)) (fun s=>p.nu.not_mem_erase (s ▸ mj)) e
  constructor
  · rintro ⟨cc,alt⟩;refine ⟨fun x mx i j mi mj hi hj=>cc x x i j mx mx mi mj hi hj .refl,?_⟩
    rcases alt with b|⟨z,mz,deg,num,absent⟩
    · exact .inl ⟨(smallEdges x0 p.u p.nu _ t.sb).mp b,cc⟩
    · exact .inr ⟨z,mz,fun ⟨x,mx,blue⟩=>absent x mx blue,(left z mz).mp (Nat.le_of_eq deg),(right z mz).mp (Nat.le_of_eq num)⟩
  · rintro ⟨one,alt⟩;rcases alt with typ|⟨z,mz,absent,deg,num⟩
    · exact ⟨typ.2,.inl ((smallEdges x0 p.u p.nu _ t.sb).mpr typ.1)⟩
    · have forcedR (x:V)(mx:x∈u):t.red x z:=(t.covers x z (rightIncl r u mx) (leftIncl r u mz) (fun s=>(p.mem x).mp mx (s ▸ mz))).resolve_right (fun e=>absent ⟨x,mx,e⟩)
      have cc: crossCondition r u t:=by
        intro x y i j mx my mi mj hi hj _;exact (one x mx i z mi mz hi (forcedR x mx)).trans (one y my j z mj mz hj (forcedR y my)).symm
      refine ⟨cc,?_⟩;by_cases b:edgeCount t.blue r≤1
      · exact .inl b
      · have ld:=(left z mz).mpr deg;have rd:=(right z mz).mpr num;have e:=edgesPerm t.blue t.sb (List.perm_cons_erase mz)
        change edgeCount t.blue r=degOn t.blue z (r.erase z)+edgeCount t.blue (r.erase z) at e
        have d:degOn t.blue z (r.erase z)=1:=by omega
        have g:edgeCount t.blue (r.erase z)=1:=by omega
        exact .inr ⟨z,mz,d,g,fun x mx h=>absent ⟨x,mx,h⟩⟩
#print axioms fullLargeIff
end A5.Components
