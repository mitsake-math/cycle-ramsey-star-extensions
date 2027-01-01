import A5Pack4C00
namespace A5.Pen.P4
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 4 p)
include h
theorem t0  : False:=by
  obtain ⟨i,j,ij,jn,par,g⟩:=h.parity
  have cover:∀i j:Fin 4,i.val<j.val → i.val%2=j.val%2 → (i.val,j.val)∈([(0,2),(1,3)] : List (Nat×Nat)):=by decide
  have which:=cover ⟨i,by omega⟩ ⟨j,jn⟩ ij par
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (fun v1 => c2 h v1) g
  · exact (fun v4 => c16 h v4) g
end A5.Pen.P4
