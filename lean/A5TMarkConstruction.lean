import A5TMarkUnique
import A5Density
namespace A5.TCount
variable {V:Type}
theorem onOpposite {q m:Nat} {p:Split V q m} {e:Option (Mark V)} (ok:OK p e) {i j:V}
    (h:on e i j):¬(i∈p.u ↔ j∈p.u):=by
  obtain ⟨a,rfl,h⟩:=h
  have x: a.x∉p.u:=(p.mem _).mp ok.2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ok.1,x]
theorem markedOld {q m:Nat} {p:Split V q m} {e:Option (Mark V)} (ok:OK p e):
    Old (isWild e) (red p e) (blue p e):=by
  classical
  refine ⟨⟨fun _ h=>h.1 Iff.rfl,redSymm _ _⟩,⟨fun _ h=>h.1 rfl,blueSymm _ _⟩,?_,?_⟩
  · intro i j ne;by_cases same:i∈p.u ↔ j∈p.u
    · exact .inr ⟨ne,.inl same⟩
    by_cases mark:on e i j
    · exact .inr ⟨ne,.inr mark⟩
    · exact .inl ⟨same,.inl mark⟩
  · intro i j;constructor
    · intro wi;obtain ⟨a,ea,_w,pa⟩:=wi;have on':on e i j:=⟨a,ea,pa⟩
      have op:=onOpposite ok on'
      exact ⟨⟨op,.inr ⟨a,ea,_w,pa⟩⟩,⟨fun h=>op (h ▸ Iff.rfl),.inr on'⟩⟩
    · rintro ⟨r,b⟩;exact r.2.resolve_left (fun no=>no (b.2.resolve_left r.1))
theorem anyMarkShape {k:Nat} (hk:1≤k) (p:Split V (2*k-1) (2*k-1)) (e:Option (Mark V)) (ok:OK p e):
    ∃t:TShape (red p e) (blue p e) k, t.p=p:=by
  obtain ⟨base,_m⟩:=List.exists_mem_of_length_pos (l:=p.u) (by rw [p.lu];omega)
  let l:=match e with|none=>base|some a=>a.u
  let r:=match e with|none=>base|some a=>a.x
  refine ⟨⟨p,l,r,fun i j same h=>h.1 same,?_⟩,rfl⟩
  intro i j mi mj blue
  obtain ⟨w,mark⟩:=(blueMarked ok mi mj).mp blue
  simp [l,r,mark]
theorem allMarksSafe {k n:Nat} (hk:1≤k) (odd:n%2=1) (p:Split V (2*k-1) (2*k-1))
    (e:Option (Mark V)) (ok:OK p e):Safe (isWild e) (red p e) (blue p e) n (2*k):=by
  classical
  obtain ⟨sr,sb,co,wi⟩:=markedOld ok
  refine ⟨sr,sb,co,wi,?_,?_⟩
  · intro cyc;apply oddNotBip odd cyc
    refine ⟨fun i=>decide (i∈p.u),?_⟩
    intro i j edge eq;apply edge.1;simpa only [decide_eq_decide] using eq
  · rintro ⟨c⟩
    obtain ⟨base,mb⟩:=List.exists_mem_of_length_pos (l:=c.s) (by rw [c.len];omega)
    let a:=match e with|none=>base|some v=>v.u
    let b:=match e with|none=>base|some v=>v.x
    have crossing (i:V) (mi:i∈c.s): (i∈p.u ↔ c.next i∈p.u) ∨ Pair a b i (c.next i):=by
      have be:=c.edge i mi;rcases be.2 with same|⟨v,ev,h⟩
      · exact .inl same
      · right;simpa [a,b,ev] using h
    have same:=oneCross c (fun i=>i∈p.u) a b crossing
    by_cases m:base∈p.u
    · have cap:=size_le c.nd (w:=p.u) (fun v mv=>(same base mb v mv).mp m)
      rw [c.len,p.lu] at cap;omega
    · have cap:=size_le c.nd (w:=p.x) (fun v mv=>(p.mem v).mpr (fun z=>m ((same base mb v mv).mpr z)))
      rw [c.len,p.lx] at cap;omega
#print axioms allMarksSafe
end A5.TCount

