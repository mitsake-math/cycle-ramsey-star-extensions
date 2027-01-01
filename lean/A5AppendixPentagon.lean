import A5OrdinaryOrder
namespace A5.App
set_option grind.warning false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem noCycle3 (G:Graph V) (ban:∀a b c,[a,b,c].Nodup → G a b → G b c → G c a → False) : ¬Nonempty (Cycle G 3):=by
  classical
  rintro ⟨c⟩
  obtain ⟨x,m⟩:=List.exists_mem_of_length_pos (l:=c.s) (by rw [c.len];decide)
  let f:=iterateStep c.next x
  obtain ⟨ret,nd,_⟩:=cycleTrace c m
  change f 3=f 0 at ret
  change [f 0,f 1,f 2].Nodup at nd
  have e (i:Nat):G (f i) (f (i+1)):=c.edge _ (traceInside c m i)
  exact ban (f 0) (f 1) (f 2) nd (e 0) (e 1) (ret ▸ e 2)
omit [DecidableEq V] in
theorem noCycle4 (G:Graph V) (ban:∀a b c d,[a,b,c,d].Nodup → G a b → G b c → G c d → G d a → False) : ¬Nonempty (Cycle G 4):=by
  classical
  rintro ⟨c⟩
  obtain ⟨x,m⟩:=List.exists_mem_of_length_pos (l:=c.s) (by rw [c.len];decide)
  let f:=iterateStep c.next x
  obtain ⟨ret,nd,_⟩:=cycleTrace c m
  change f 4=f 0 at ret
  change [f 0,f 1,f 2,f 3].Nodup at nd
  have e (i:Nat):G (f i) (f (i+1)):=c.edge _ (traceInside c m i)
  exact ban (f 0) (f 1) (f 2) (f 3) nd (e 0) (e 1) (e 2) (ret ▸ e 3)
def redPent (x y:Fin 5) : Prop:=(x.val+1)%5=y.val ∨ (y.val+1)%5=x.val
def bluePent (x y:Fin 5) : Prop:=x≠y ∧ ¬ redPent x y
instance (x y:Fin 5) : Decidable (redPent x y):=inferInstanceAs (Decidable (_ ∨ _))
instance (x y:Fin 5) : Decidable (bluePent x y):=inferInstanceAs (Decidable (_ ∧ _))
instance (G:Graph V) [DecidableRel G] (l:List V) : DecidableRel (adjoin G l)
  | none,none=>isFalse id
  | some _,some _=>inferInstanceAs (Decidable (G _ _))
  | some _,none|none,some _=>inferInstanceAs (Decidable (_ ∈ l))
local instance optAll {α:Type} (P:Option α→Prop) [Decidable (P none)] [Decidable (∀a,P (some a))] : Decidable (∀a,P a):=
  decidable_of_iff (P none ∧ ∀a,P (some a)) ⟨fun ⟨n,s⟩ x=>by cases x with | none=>exact n | some x=>exact s x,fun h=>⟨h none,fun a=>h (some a)⟩⟩
theorem redPentSimple:Simple redPent:=by
  constructor <;> decide
theorem bluePentSimple:Simple bluePent:=by
  constructor <;> decide
theorem pentAttains3:Attains (fun (_ _:Fin 5)=>False) 3 3 4:=by
  refine ⟨redPent,bluePent,[0,2],[3,4],redPentSimple,bluePentSimple,?_,?_,by decide,rfl,?_,?_⟩
  · decide
  · decide
  · apply noCycle3
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [adjoin,redPent,bluePent] <;> omega
  · apply noCycle3
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [adjoin,redPent,bluePent] <;> omega
#print axioms pentAttains3
theorem pentAttains4:Attains (fun (_ _:Fin 5)=>False) 4 4 4:=by
  refine ⟨redPent,bluePent,[0,1],[2,4],redPentSimple,bluePentSimple,?_,?_,by decide,rfl,?_,?_⟩
  · decide
  · decide
  · apply noCycle4
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp [adjoin,redPent,bluePent] <;> omega
  · apply noCycle4
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp [adjoin,redPent,bluePent] <;> omega
#print axioms pentAttains4
end A5.App

