import A5FastCatalog
namespace A5.Interval.Seven
abbrev remaining(s:List (Fin 7)):List (Fin 7):=(List.finRange 7).filter (fun x=>decide (x∉s))
theorem remMem(s:List (Fin 7))(x:Fin 7):x∈remaining s ↔ x∉s:=by
  have full:∀y:Fin 7,y∈List.finRange 7:=by decide
  simp only [remaining,List.mem_filter,decide_eq_true_eq,full,true_and]
def tails (a b c:Fin 7):List Hex:=(remaining [a,b,c]).flatMap fun d=>(remaining [a,b,c,d]).flatMap fun e=>(remaining [a,b,c,d,e]).map fun f=>(a,b,c,d,e,f)
def trip (a b c:Fin 7):Bool:=if a=b ∨ a=c ∨ b=c then true else (tails a b c).all quick
theorem byTrip (a b c d e f:Fin 7)(h:(vertices (a,b,c,d,e,f)).Nodup)(t:trip a b c=true):quick (a,b,c,d,e,f)=true:=by
  have hn:=h
  simp only [vertices,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at hn
  obtain ⟨⟨ab,ac,ad,ae,af⟩,⟨bc,bd,be,bf⟩,⟨cd,ce,cf⟩,⟨de,df⟩,ef⟩:=hn
  have eq:¬(a=b ∨ a=c ∨ b=c):=by simp [ab,ac,bc]
  rw [trip,if_neg eq] at t
  apply List.all_eq_true.mp t
  apply List.mem_flatMap.mpr;refine ⟨d,(remMem _ _).mpr ?_,?_⟩
  · simp [Ne.symm ad,Ne.symm bd,Ne.symm cd]
  · apply List.mem_flatMap.mpr;refine ⟨e,(remMem _ _).mpr ?_,?_⟩
    · simp [Ne.symm ae,Ne.symm be,Ne.symm ce,Ne.symm de]
    · apply List.mem_map.mpr;refine ⟨f,(remMem _ _).mpr ?_,rfl⟩
      simp [Ne.symm af,Ne.symm bf,Ne.symm cf,Ne.symm df,Ne.symm ef.1]
#print axioms byTrip
end A5.Interval.Seven
