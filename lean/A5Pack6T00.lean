import A5Pack6C00
namespace A5.Pen.P6
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 6 p)
include h
theorem t0  : False:=by
  obtain ⟨i,j,ij,jn,par,g⟩:=h.parity
  have cover:∀i j:Fin 6,i.val<j.val → i.val%2=j.val%2 → (i.val,j.val)∈([(0,2),(0,4),(1,3),(1,5),(2,4),(3,5)] : List (Nat×Nat)):=by decide
  have which:=cover ⟨i,by omega⟩ ⟨j,jn⟩ ij par
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (fun v1 => c2 h v1) g
  · exact (fun v3 => c8 h v3) g
  · exact (fun v6 => c64 h v6) g
  · exact (fun v8 => c256 h v8) g
  · exact (fun v10 => c1024 h v10) g
  · exact (fun v13 => c8192 h v13) g
end A5.Pen.P6
