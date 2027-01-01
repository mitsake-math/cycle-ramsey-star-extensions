import A5Pack12C06
namespace A5.Pen.P12
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 12 p)
include h
theorem t48 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : ¬ p 3 11) (v48 : ¬ p 5 9) (v50 : ¬ p 5 11) (v59 : ¬ p 7 11) : False:=by
  obtain ⟨i,j,ij,jn,par,g⟩:=h.parity
  have cover:∀i j:Fin 12,i.val<j.val → i.val%2=j.val%2 → (i.val,j.val)∈([(0,2),(0,4),(0,6),(0,8),(0,10),(1,3),(1,5),(1,7),(1,9),(1,11),(2,4),(2,6),(2,8),(2,10),(3,5),(3,7),(3,9),(3,11),(4,6),(4,8),(4,10),(5,7),(5,9),(5,11),(6,8),(6,10),(7,9),(7,11),(8,10),(9,11)] : List (Nat×Nat)):=by decide
  have which:=cover ⟨i,by omega⟩ ⟨j,jn⟩ ij par
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (fun v1 => c2 h v1) g
  · exact v3 g
  · exact v5 g
  · exact v7 g
  · exact (fun v9 => c512 h v9) g
  · exact (fun v12 => c4096 h v12) g
  · exact v14 g
  · exact v16 g
  · exact v18 g
  · exact (fun v20 => c1048576 h v20) g
  · exact (fun v22 => c4194304 h v22) g
  · exact v24 g
  · exact v26 g
  · exact v28 g
  · exact (fun v31 => c2147483648 h v31) g
  · exact v33 g
  · exact v35 g
  · exact v37 g
  · exact (fun v39 => c549755813888 h v39) g
  · exact v41 g
  · exact v43 g
  · exact (fun v46 => c70368744177664 h v46) g
  · exact v48 g
  · exact v50 g
  · exact (fun v52 => c4503599627370496 h v52) g
  · exact v54 g
  · exact (fun v57 => c144115188075855872 h v57) g
  · exact v59 g
  · exact (fun v61 => c2305843009213693952 h v61) g
  · exact (fun v64 => c18446744073709551616 h v64) g
def b47 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,8),.absent (0,9),.absent (0,10),.absent (1,3),.absent (1,5),.absent (1,7),.absent (1,8),.absent (1,9),.absent (1,11),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,10),.absent (3,5),.absent (3,7),.absent (3,9),.absent (3,11),.absent (4,6),.absent (4,8),.absent (4,10),.absent (5,7),.absent (5,9),.absent (5,10),.absent (5,11),.absent (6,8),.absent (6,9),.absent (6,10),.absent (7,9),.absent (8,10),.absent (9,11),.excl (0,3) (2,9),.excl (1,4) (3,8),.excl (2,5) (3,10),.excl (3,6) (4,9),.excl (0,7) (5,8),.excl (1,10) (6,11),.one (0,1),.one (0,5),.one (0,11),.one (1,2),.one (1,6),.one (2,3),.one (2,7),.one (2,11),.one (3,4),.one (4,5),.one (4,7),.one (4,11),.one (5,6),.one (6,7),.one (7,8),.one (7,10),.one (7,11),.one (8,9),.one (8,11),.one (9,10),.one (10,11)]
theorem t47 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : ¬ p 3 11) (v48 : ¬ p 5 9) (v50 : ¬ p 5 11) (v59 : p 7 11) : False:=by
  apply Pack.contradiction h b47
  · exact ⟨(fun v1 => c2 h v1),v3,v5,v7,(fun v8 => c576460752303423744 h v8 v59),(fun v9 => c512 h v9),(fun v12 => c4096 h v12),v14,v16,(fun v17 => c576460752303554560 h v17 v59),v18,(fun v20 => c1048576 h v20),(fun v22 => c4194304 h v22),v24,v26,v28,(fun v31 => c2147483648 h v31),v33,v35,v37,(fun v39 => c549755813888 h v39),v41,v43,(fun v46 => c70368744177664 h v46),v48,(fun v49 => c577023702256844800 h v49 v59),v50,(fun v52 => c4503599627370496 h v52),(fun v53 => c585467951558164480 h v53 v59),v54,(fun v57 => c144115188075855872 h v57),(fun v61 => c2305843009213693952 h v61),(fun v64 => c18446744073709551616 h v64),(fun v2 v27 => c576460752437641220 h v2 v27 v59),(fun v13 v34 => c576460769483300864 h v13 v34 v59),(fun v23 v36 => c576460821031288832 h v23 v36 v59),(fun v32 v42 => c576465154644901888 h v32 v42 v59),(fun v6 v47 => c576601489791778880 h v6 v47 v59),(fun v19 v55 => c612489549322911744 h v19 v55 v59),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t46 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : ¬ p 3 11) (v48 : ¬ p 5 9) (v50 : ¬ p 5 11) : False:=by
  by_cases v59:p 7 11
  · exact t47 h v3 v7 v41 v5 v26 v24 v28 v54 v43 v14 v16 v18 v33 v35 v37 v48 v50 v59
  · exact t48 h v3 v7 v41 v5 v26 v24 v28 v54 v43 v14 v16 v18 v33 v35 v37 v48 v50 v59
def b45 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,7),.absent (0,8),.absent (0,10),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,9),.absent (1,11),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,10),.absent (3,5),.absent (3,7),.absent (3,9),.absent (3,10),.absent (3,11),.absent (4,6),.absent (4,8),.absent (4,9),.absent (4,10),.absent (5,7),.absent (5,9),.absent (6,8),.absent (6,10),.absent (7,9),.absent (8,10),.absent (9,11),.excl (0,3) (1,10),.excl (1,4) (2,9),.excl (0,5) (3,6),.excl (0,9) (3,8),.excl (1,8) (7,11),.excl (4,7) (5,10),.one (0,1),.one (0,11),.one (1,2),.one (2,3),.one (2,5),.one (2,7),.one (2,11),.one (3,4),.one (4,5),.one (4,11),.one (5,6),.one (5,8),.one (5,11),.one (6,7),.one (6,9),.one (6,11),.one (7,8),.one (7,10),.one (8,9),.one (8,11),.one (9,10),.one (10,11)]
theorem t45 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : ¬ p 3 11) (v48 : ¬ p 5 9) (v50 : p 5 11) : False:=by
  apply Pack.contradiction h b45
  · exact ⟨(fun v1 => c2 h v1),v3,v5,(fun v6 => c1125899906842688 h v6 v50),v7,(fun v9 => c512 h v9),(fun v12 => c4096 h v12),v14,(fun v15 => c1125899906875392 h v15 v50),v16,v18,(fun v20 => c1048576 h v20),(fun v22 => c4194304 h v22),v24,v26,v28,(fun v31 => c2147483648 h v31),v33,v35,(fun v36 => c1125968626319360 h v36 v50),v37,(fun v39 => c549755813888 h v39),v41,(fun v42 => c1130297953353728 h v42 v50),v43,(fun v46 => c70368744177664 h v46),v48,(fun v52 => c4503599627370496 h v52),v54,(fun v57 => c144115188075855872 h v57),(fun v61 => c2305843009213693952 h v61),(fun v64 => c18446744073709551616 h v64),(fun v2 v19 => c1125899907366916 h v2 v19 v50),(fun v13 v27 => c1125900041068544 h v13 v27 v50),(fun v4 v32 => c1125904201809936 h v4 v32 v50),(fun v8 v34 => c1125917086712064 h v8 v34 v50),(fun v17 v59 => c576460752303554560 h v17 v59),(fun v40 v49 => c1689949371891712 h v40 v49 v50),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t44 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : ¬ p 3 11) (v48 : ¬ p 5 9) : False:=by
  by_cases v50:p 5 11
  · exact t45 h v3 v7 v41 v5 v26 v24 v28 v54 v43 v14 v16 v18 v33 v35 v37 v48 v50
  · exact t46 h v3 v7 v41 v5 v26 v24 v28 v54 v43 v14 v16 v18 v33 v35 v37 v48 v50
def b43 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,8),.absent (0,10),.absent (1,3),.absent (1,5),.absent (1,7),.absent (1,9),.absent (1,11),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,10),.absent (3,5),.absent (3,7),.absent (3,8),.absent (3,9),.absent (3,11),.absent (4,6),.absent (4,7),.absent (4,8),.absent (4,10),.absent (5,7),.absent (6,8),.absent (6,10),.absent (6,11),.absent (7,9),.absent (7,10),.absent (8,10),.absent (9,11),.excl (0,9) (7,11),.excl (0,3) (1,8),.excl (0,7) (1,10),.excl (1,4) (2,7),.excl (1,6) (2,11),.excl (3,6) (5,8),.excl (4,9) (5,11),.excl (6,9) (8,11),.one (0,1),.one (0,5),.one (0,11),.one (1,2),.one (2,3),.one (2,5),.one (2,9),.one (3,4),.one (3,10),.one (4,5),.one (4,11),.one (5,6),.one (5,9),.one (5,10),.one (6,7),.one (7,8),.one (8,9),.one (9,10),.one (10,11)]
theorem t43 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : ¬ p 3 11) (v48 : p 5 9) : False:=by
  apply Pack.contradiction h b43
  · exact ⟨(fun v1 => c2 h v1),v3,v5,v7,(fun v9 => c512 h v9),(fun v12 => c4096 h v12),v14,v16,v18,(fun v20 => c1048576 h v20),(fun v22 => c4194304 h v22),v24,v26,v28,(fun v31 => c2147483648 h v31),v33,(fun v34 => c281492156579840 h v34 v48),v35,v37,(fun v39 => c549755813888 h v39),(fun v40 => c282574488338432 h v40 v48),v41,v43,(fun v46 => c70368744177664 h v46),(fun v52 => c4503599627370496 h v52),v54,(fun v55 => c36310271995674624 h v48 v55),(fun v57 => c144115188075855872 h v57),(fun v58 => c288511851128422400 h v48 v58),(fun v61 => c2305843009213693952 h v61),(fun v64 => c18446744073709551616 h v64),(fun v8 v59 => c576460752303423744 h v8 v59),(fun v2 v17 => c281474976841732 h v2 v17 v48),(fun v6 v19 => c281474977235008 h v6 v19 v48),(fun v13 v25 => c281475010273280 h v13 v25 v48),(fun v15 v29 => c281475513614336 h v15 v29 v48),(fun v32 v47 => c422216760033280 h v32 v47 v48),(fun v42 v50 => c1130297953353728 h v42 v50),(fun v53 v62 => c4620974692658839552 h v48 v53 v62),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t42 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : ¬ p 3 11) : False:=by
  by_cases v48:p 5 9
  · exact t43 h v3 v7 v41 v5 v26 v24 v28 v54 v43 v14 v16 v18 v33 v35 v37 v48
  · exact t44 h v3 v7 v41 v5 v26 v24 v28 v54 v43 v14 v16 v18 v33 v35 v37 v48
def b41 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,8),.absent (0,10),.absent (1,3),.absent (1,4),.absent (1,5),.absent (1,7),.absent (1,9),.absent (1,10),.absent (1,11),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,9),.absent (2,10),.absent (3,5),.absent (3,7),.absent (3,9),.absent (4,6),.absent (4,8),.absent (4,10),.absent (5,7),.absent (6,8),.absent (6,10),.absent (7,9),.absent (8,10),.absent (9,11),.excl (3,8) (5,9),.excl (0,3) (2,5),.excl (0,9) (2,11),.excl (0,7) (5,8),.excl (3,10) (5,11),.excl (6,9) (7,11),.excl (1,6) (4,7),.excl (1,8) (7,10),.excl (2,7) (5,10),.one (0,1),.one (0,11),.one (1,2),.one (2,3),.one (3,4),.one (3,6),.one (3,11),.one (4,5),.one (4,9),.one (4,11),.one (5,6),.one (6,7),.one (6,11),.one (7,8),.one (8,9),.one (8,11),.one (9,10),.one (10,11)]
theorem t41 (v3 : ¬ p 0 4) (v7 : ¬ p 0 8) (v41 : ¬ p 4 8) (v5 : ¬ p 0 6) (v26 : ¬ p 2 8) (v24 : ¬ p 2 6) (v28 : ¬ p 2 10) (v54 : ¬ p 6 10) (v43 : ¬ p 4 10) (v14 : ¬ p 1 5) (v16 : ¬ p 1 7) (v18 : ¬ p 1 9) (v33 : ¬ p 3 7) (v35 : ¬ p 3 9) (v37 : p 3 11) : False:=by
  apply Pack.contradiction h b41
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c137438953488 h v4 v37),v5,v7,(fun v9 => c512 h v9),(fun v12 => c4096 h v12),(fun v13 => c137438961664 h v13 v37),v14,v16,v18,(fun v19 => c137439477760 h v19 v37),(fun v20 => c1048576 h v20),(fun v22 => c4194304 h v22),v24,v26,(fun v27 => c137573171200 h v27 v37),v28,(fun v31 => c2147483648 h v31),v33,v35,(fun v39 => c549755813888 h v39),v41,v43,(fun v46 => c70368744177664 h v46),(fun v52 => c4503599627370496 h v52),v54,(fun v57 => c144115188075855872 h v57),(fun v61 => c2305843009213693952 h v61),(fun v64 => c18446744073709551616 h v64),(fun v34 v48 => c281492156579840 h v34 v48),(fun v2 v23 => c137447342084 h v2 v23 v37),(fun v8 v29 => c137975824640 h v8 v29 v37),(fun v6 v47 => c140874927308864 h v6 v37 v47),(fun v36 v50 => c1125968626319360 h v36 v50),(fun v53 v59 => c585467951558164480 h v53 v59),(fun v15 v40 => c1236950614016 h v15 v37 v40),(fun v17 v58 => c288230513590796288 h v17 v37 v58),(fun v25 v49 => c563087425929216 h v25 v37 v49),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P12
