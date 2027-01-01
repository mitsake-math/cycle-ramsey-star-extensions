import A5Pack14C12
namespace A5.Pen.P14
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {p:Graph Nat} (h:Data 14 p)
include h
theorem t76 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : ¬ p 4 12) (v60 : ¬ p 5 11) (v62 : ¬ p 5 13) (v68 : ¬ p 6 12) : False:=by
  obtain ⟨i,j,ij,jn,par,g⟩:=h.parity
  have cover:∀i j:Fin 14,i.val<j.val → i.val%2=j.val%2 → (i.val,j.val)∈([(0,2),(0,4),(0,6),(0,8),(0,10),(0,12),(1,3),(1,5),(1,7),(1,9),(1,11),(1,13),(2,4),(2,6),(2,8),(2,10),(2,12),(3,5),(3,7),(3,9),(3,11),(3,13),(4,6),(4,8),(4,10),(4,12),(5,7),(5,9),(5,11),(5,13),(6,8),(6,10),(6,12),(7,9),(7,11),(7,13),(8,10),(8,12),(9,11),(9,13),(10,12),(11,13)] : List (Nat×Nat)):=by decide
  have which:=cover ⟨i,by omega⟩ ⟨j,jn⟩ ij par
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (fun v1 => c2 h v1) g
  · exact v3 g
  · exact v5 g
  · exact v7 g
  · exact v9 g
  · exact (fun v11 => c2048 h v11) g
  · exact (fun v14 => c16384 h v14) g
  · exact v16 g
  · exact v18 g
  · exact v20 g
  · exact v22 g
  · exact (fun v24 => c16777216 h v24) g
  · exact (fun v26 => c67108864 h v26) g
  · exact v28 g
  · exact v30 g
  · exact v32 g
  · exact v34 g
  · exact (fun v37 => c137438953472 h v37) g
  · exact v39 g
  · exact v41 g
  · exact v43 g
  · exact v45 g
  · exact (fun v47 => c140737488355328 h v47) g
  · exact v49 g
  · exact v51 g
  · exact v53 g
  · exact (fun v56 => c72057594037927936 h v56) g
  · exact v58 g
  · exact v60 g
  · exact v62 g
  · exact (fun v64 => c18446744073709551616 h v64) g
  · exact v66 g
  · exact v68 g
  · exact (fun v71 => c2361183241434822606848 h v71) g
  · exact v73 g
  · exact v75 g
  · exact (fun v77 => c151115727451828646838272 h v77) g
  · exact v79 g
  · exact (fun v82 => c4835703278458516698824704 h v82) g
  · exact v84 g
  · exact (fun v86 => c77371252455336267181195264 h v86) g
  · exact (fun v89 => c618970019642690137449562112 h v89) g
def b75 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,7),.absent (0,8),.absent (0,10),.absent (0,12),.absent (1,3),.absent (1,5),.absent (1,7),.absent (1,9),.absent (1,11),.absent (1,13),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,10),.absent (2,12),.absent (3,5),.absent (3,7),.absent (3,9),.absent (3,11),.absent (3,13),.absent (4,6),.absent (4,8),.absent (4,10),.absent (4,11),.absent (4,12),.absent (5,7),.absent (5,9),.absent (5,10),.absent (5,11),.absent (5,13),.absent (6,8),.absent (6,10),.absent (7,9),.absent (7,11),.absent (7,13),.absent (8,10),.absent (8,12),.absent (8,13),.absent (9,11),.absent (9,13),.absent (10,12),.absent (11,13),.excl (0,3) (2,7),.excl (1,4) (2,11),.excl (1,8) (2,13),.excl (2,5) (3,10),.excl (0,5) (1,10),.excl (3,8) (4,13),.excl (0,9) (5,8),.excl (0,11) (5,12),.excl (4,7) (6,11),.excl (4,9) (8,11),.excl (7,12) (10,13),.one (0,1),.one (0,13),.one (1,2),.one (1,6),.one (1,12),.one (2,3),.one (2,9),.one (3,4),.one (3,6),.one (3,12),.one (4,5),.one (5,6),.one (6,7),.one (6,9),.one (6,12),.one (6,13),.one (7,8),.one (7,10),.one (8,9),.one (9,10),.one (9,12),.one (10,11),.one (11,12),.one (12,13)]
theorem t75 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : ¬ p 4 12) (v60 : ¬ p 5 11) (v62 : ¬ p 5 13) (v68 : p 6 12) : False:=by
  apply Pack.contradiction h b75
  · exact ⟨(fun v1 => c2 h v1),v3,v5,(fun v6 => c295147905179352825920 h v6 v68),v7,v9,(fun v11 => c2048 h v11),(fun v14 => c16384 h v14),v16,v18,v20,v22,(fun v24 => c16777216 h v24),(fun v26 => c67108864 h v26),v28,v30,v32,v34,(fun v37 => c137438953472 h v37),v39,v41,v43,v45,(fun v47 => c140737488355328 h v47),v49,v51,(fun v52 => c295152408778980196352 h v52 v68),v53,(fun v56 => c72057594037927936 h v56),v58,(fun v59 => c295724365931656249344 h v59 v68),v60,v62,(fun v64 => c18446744073709551616 h v64),v66,(fun v71 => c2361183241434822606848 h v71),v73,v75,(fun v77 => c151115727451828646838272 h v77),v79,(fun v80 => c1209220967519808527532032 h v68 v80),(fun v82 => c4835703278458516698824704 h v82),v84,(fun v86 => c77371252455336267181195264 h v86),(fun v89 => c618970019642690137449562112 h v89),(fun v2 v29 => c295147905179889696772 h v2 v29 v68),(fun v15 v33 => c295147905187942793216 h v15 v33 v68),(fun v19 v35 => c295147905213713088512 h v19 v35 v68),(fun v27 v42 => c295147909577533554688 h v27 v42 v68),(fun v4 v21 => c295147905179354923024 h v4 v21 v68),(fun v40 v54 => c295165920677373935616 h v40 v54 v68),(fun v8 v57 => c295292020367428681984 h v8 v57 v68),(fun v10 v61 => c297453748188566520832 h v10 v61 v68),(fun v48 v67 => c442722139244005949440 h v48 v67 v68),(fun v50 v78 => c302526603934736553345024 h v50 v68 v78),(fun v74 v87 => c154761689524509192296071168 h v68 v74 v87),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t74 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : ¬ p 4 12) (v60 : ¬ p 5 11) (v62 : ¬ p 5 13) : False:=by
  by_cases v68:p 6 12
  · exact t75 h v3 v9 v49 v7 v79 v5 v28 v30 v84 v16 v39 v18 v22 v73 v20 v75 v34 v45 v58 v66 v32 v41 v43 v51 v53 v60 v62 v68
  · exact t76 h v3 v9 v49 v7 v79 v5 v28 v30 v84 v16 v39 v18 v22 v73 v20 v75 v34 v45 v58 v66 v32 v41 v43 v51 v53 v60 v62 v68
def b73 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,7),.absent (0,8),.absent (0,10),.absent (0,12),.absent (1,3),.absent (1,5),.absent (1,6),.absent (1,7),.absent (1,9),.absent (1,11),.absent (1,13),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,10),.absent (2,12),.absent (3,5),.absent (3,7),.absent (3,9),.absent (3,11),.absent (3,12),.absent (3,13),.absent (4,6),.absent (4,8),.absent (4,10),.absent (4,11),.absent (4,12),.absent (5,7),.absent (5,9),.absent (5,11),.absent (6,8),.absent (6,10),.absent (7,9),.absent (7,11),.absent (7,13),.absent (8,10),.absent (8,12),.absent (9,11),.absent (9,13),.absent (10,12),.absent (11,13),.excl (5,10) (6,12),.excl (1,8) (6,9),.excl (0,9) (7,10),.excl (4,9) (8,11),.excl (3,10) (9,12),.excl (0,3) (1,12),.excl (1,4) (2,11),.excl (0,5) (3,6),.excl (0,11) (4,13),.excl (4,7) (5,12),.excl (1,10) (6,11),.excl (3,8) (7,12),.one (0,1),.one (0,13),.one (1,2),.one (2,3),.one (2,5),.one (2,7),.one (2,9),.one (2,13),.one (3,4),.one (4,5),.one (5,6),.one (5,8),.one (5,13),.one (6,7),.one (6,13),.one (7,8),.one (8,9),.one (8,13),.one (9,10),.one (10,11),.one (10,13),.one (11,12),.one (12,13)]
theorem t73 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : ¬ p 4 12) (v60 : ¬ p 5 11) (v62 : p 5 13) : False:=by
  apply Pack.contradiction h b73
  · exact ⟨(fun v1 => c2 h v1),v3,v5,(fun v6 => c4611686018427387968 h v6 v62),v7,v9,(fun v11 => c2048 h v11),(fun v14 => c16384 h v14),v16,(fun v17 => c4611686018427518976 h v17 v62),v18,v20,v22,(fun v24 => c16777216 h v24),(fun v26 => c67108864 h v26),v28,v30,v32,v34,(fun v37 => c137438953472 h v37),v39,v41,v43,(fun v44 => c4611703610613432320 h v44 v62),v45,(fun v47 => c140737488355328 h v47),v49,v51,(fun v52 => c4616189618054758400 h v52 v62),v53,(fun v56 => c72057594037927936 h v56),v58,v60,(fun v64 => c18446744073709551616 h v64),v66,(fun v71 => c2361183241434822606848 h v71),v73,v75,(fun v77 => c151115727451828646838272 h v77),v79,(fun v82 => c4835703278458516698824704 h v82),v84,(fun v86 => c77371252455336267181195264 h v86),(fun v89 => c618970019642690137449562112 h v89),(fun v59 v68 => c295724365931656249344 h v59 v68),(fun v19 v65 => c41505174165847015424 h v19 v62 v65),(fun v8 v72 => c4726978168888072601856 h v8 v62 v72),(fun v50 v78 => c302236067715575627907072 h v50 v62 v78),(fun v42 v83 => c9671411168607449871548416 h v42 v62 v83),(fun v2 v23 => c4611686018435776516 h v2 v23 v62),(fun v15 v33 => c4611686027017355264 h v15 v33 v62),(fun v4 v38 => c4611686293305294864 h v4 v38 v62),(fun v10 v54 => c4629700416936870912 h v10 v54 v62),(fun v48 v61 => c6917810502617792512 h v48 v61 v62),(fun v21 v67 => c152185638608105897984 h v21 v62 v67),(fun v40 v74 => c18894077618596519870464 h v40 v62 v74),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t72 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : ¬ p 4 12) (v60 : ¬ p 5 11) : False:=by
  by_cases v62:p 5 13
  · exact t73 h v3 v9 v49 v7 v79 v5 v28 v30 v84 v16 v39 v18 v22 v73 v20 v75 v34 v45 v58 v66 v32 v41 v43 v51 v53 v60 v62
  · exact t74 h v3 v9 v49 v7 v79 v5 v28 v30 v84 v16 v39 v18 v22 v73 v20 v75 v34 v45 v58 v66 v32 v41 v43 v51 v53 v60 v62
def b71 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,6),.absent (0,8),.absent (0,10),.absent (0,12),.absent (1,3),.absent (1,5),.absent (1,7),.absent (1,9),.absent (1,11),.absent (1,13),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,10),.absent (2,12),.absent (3,5),.absent (3,7),.absent (3,9),.absent (3,10),.absent (3,11),.absent (3,13),.absent (4,6),.absent (4,8),.absent (4,9),.absent (4,10),.absent (4,12),.absent (5,7),.absent (5,9),.absent (6,8),.absent (6,10),.absent (6,13),.absent (7,9),.absent (7,11),.absent (7,12),.absent (7,13),.absent (8,10),.absent (8,12),.absent (9,11),.absent (9,13),.absent (10,12),.absent (11,13),.excl (0,3) (1,10),.excl (0,7) (1,12),.excl (1,4) (2,9),.excl (1,6) (2,13),.excl (2,7) (3,12),.excl (0,9) (4,13),.excl (3,6) (5,12),.excl (4,7) (6,9),.excl (3,8) (7,10),.excl (6,11) (9,12),.excl (5,10) (6,12),.excl (4,11) (5,13),.one (0,1),.one (0,5),.one (0,11),.one (0,13),.one (1,2),.one (1,8),.one (2,3),.one (2,5),.one (2,11),.one (3,4),.one (4,5),.one (5,6),.one (5,8),.one (5,11),.one (6,7),.one (7,8),.one (8,9),.one (8,11),.one (8,13),.one (9,10),.one (10,11),.one (10,13),.one (11,12),.one (12,13)]
theorem t71 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : ¬ p 4 12) (v60 : p 5 11) : False:=by
  apply Pack.contradiction h b71
  · exact ⟨(fun v1 => c2 h v1),v3,v5,v7,v9,(fun v11 => c2048 h v11),(fun v14 => c16384 h v14),v16,v18,v20,v22,(fun v24 => c16777216 h v24),(fun v26 => c67108864 h v26),v28,v30,v32,v34,(fun v37 => c137438953472 h v37),v39,v41,(fun v42 => c1152925902653358080 h v42 v60),v43,v45,(fun v47 => c140737488355328 h v47),v49,(fun v50 => c1154047404513689600 h v50 v60),v51,v53,(fun v56 => c72057594037927936 h v56),v58,(fun v64 => c18446744073709551616 h v64),v66,(fun v69 => c591448731863312498688 h v60 v69),(fun v71 => c2361183241434822606848 h v71),v73,(fun v74 => c18890618852983187701760 h v60 v74),v75,(fun v77 => c151115727451828646838272 h v77),v79,(fun v82 => c4835703278458516698824704 h v82),v84,(fun v86 => c77371252455336267181195264 h v86),(fun v89 => c618970019642690137449562112 h v89),(fun v2 v21 => c1152921504608944132 h v2 v21 v60),(fun v6 v23 => c1152921504615235648 h v6 v23 v60),(fun v15 v31 => c1152921506754363392 h v15 v31 v60),(fun v17 v35 => c1152921538966716416 h v17 v35 v60),(fun v29 v44 => c1152939097329762304 h v29 v44 v60),(fun v8 v54 => c1170935903116329216 h v8 v54 v60),(fun v38 v61 => c3458764788698447872 h v38 v60 v61),(fun v48 v65 => c38046691127002660864 h v48 v60 v65),(fun v40 v72 => c4723519405473763688448 h v40 v60 v72),(fun v67 v83 => c9671555283791127680909312 h v60 v67 v83),(fun v59 v68 => c295724365931656249344 h v59 v68),(fun v52 v62 => c4616189618054758400 h v52 v62),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
theorem t70 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : ¬ p 4 12) : False:=by
  by_cases v60:p 5 11
  · exact t71 h v3 v9 v49 v7 v79 v5 v28 v30 v84 v16 v39 v18 v22 v73 v20 v75 v34 v45 v58 v66 v32 v41 v43 v51 v53 v60
  · exact t72 h v3 v9 v49 v7 v79 v5 v28 v30 v84 v16 v39 v18 v22 v73 v20 v75 v34 v45 v58 v66 v32 v41 v43 v51 v53 v60
def b69 : List Pack.Bin:=[.absent (0,2),.absent (0,4),.absent (0,5),.absent (0,6),.absent (0,8),.absent (0,10),.absent (0,12),.absent (1,3),.absent (1,5),.absent (1,7),.absent (1,9),.absent (1,11),.absent (1,13),.absent (2,4),.absent (2,6),.absent (2,8),.absent (2,10),.absent (2,11),.absent (2,12),.absent (3,5),.absent (3,7),.absent (3,9),.absent (3,10),.absent (3,11),.absent (3,13),.absent (4,6),.absent (4,8),.absent (4,10),.absent (5,7),.absent (5,9),.absent (6,8),.absent (6,10),.absent (6,13),.absent (7,9),.absent (7,11),.absent (7,13),.absent (8,10),.absent (8,12),.absent (9,11),.absent (9,13),.absent (10,12),.absent (11,13),.excl (4,9) (5,11),.excl (0,7) (5,8),.excl (3,8) (7,10),.excl (2,9) (8,11),.excl (6,9) (8,13),.excl (0,3) (1,10),.excl (0,11) (2,13),.excl (2,5) (4,13),.excl (0,9) (5,10),.excl (2,7) (6,11),.excl (5,12) (10,13),.excl (1,6) (5,13),.excl (4,11) (6,12),.one (0,1),.one (0,13),.one (1,2),.one (1,4),.one (1,8),.one (1,12),.one (2,3),.one (3,4),.one (3,6),.one (3,12),.one (4,5),.one (4,7),.one (4,12),.one (5,6),.one (6,7),.one (7,8),.one (7,12),.one (8,9),.one (9,10),.one (9,12),.one (10,11),.one (11,12),.one (12,13)]
theorem t69 (v3 : ¬ p 0 4) (v9 : ¬ p 0 10) (v49 : ¬ p 4 8) (v7 : ¬ p 0 8) (v79 : ¬ p 8 12) (v5 : ¬ p 0 6) (v28 : ¬ p 2 6) (v30 : ¬ p 2 8) (v84 : ¬ p 9 13) (v16 : ¬ p 1 5) (v39 : ¬ p 3 7) (v18 : ¬ p 1 7) (v22 : ¬ p 1 11) (v73 : ¬ p 7 11) (v20 : ¬ p 1 9) (v75 : ¬ p 7 13) (v34 : ¬ p 2 12) (v45 : ¬ p 3 13) (v58 : ¬ p 5 9) (v66 : ¬ p 6 10) (v32 : ¬ p 2 10) (v41 : ¬ p 3 9) (v43 : ¬ p 3 11) (v51 : ¬ p 4 10) (v53 : p 4 12) : False:=by
  apply Pack.contradiction h b69
  · exact ⟨(fun v1 => c2 h v1),v3,(fun v4 => c9007199254741008 h v4 v53),v5,v7,v9,(fun v11 => c2048 h v11),(fun v14 => c16384 h v14),v16,v18,v20,v22,(fun v24 => c16777216 h v24),(fun v26 => c67108864 h v26),v28,v30,v32,(fun v33 => c9007207844675584 h v33 v53),v34,(fun v37 => c137438953472 h v37),v39,v41,(fun v42 => c9011597301252096 h v42 v53),v43,v45,(fun v47 => c140737488355328 h v47),v49,v51,(fun v56 => c72057594037927936 h v56),v58,(fun v64 => c18446744073709551616 h v64),v66,(fun v69 => c590304817557960392704 h v53 v69),(fun v71 => c2361183241434822606848 h v71),v73,v75,(fun v77 => c151115727451828646838272 h v77),v79,(fun v82 => c4835703278458516698824704 h v82),v84,(fun v86 => c77371252455336267181195264 h v86),(fun v89 => c618970019642690137449562112 h v89),(fun v50 v60 => c1154047404513689600 h v50 v60),(fun v6 v57 => c153122387330596928 h v6 v53 v57),(fun v40 v72 => c4722375491168411582464 h v40 v53 v72),(fun v31 v78 => c302231463910858695901184 h v31 v53 v78),(fun v65 v80 => c1208962722109975848550400 h v53 v65 v80),(fun v2 v21 => c9007199256838148 h v2 v21 v53),(fun v10 v35 => c9007233614480384 h v10 v35 v53),(fun v27 v54 => c27021597898440704 h v27 v53 v54),(fun v8 v59 => c585467951558164736 h v8 v53 v59),(fun v29 v67 => c147582959789468024832 h v29 v53 v67),(fun v61 v87 => c154742507225522742830825472 h v53 v61 v87),(fun v17 v62 => c4611686018427518976 h v17 v62),(fun v52 v68 => c295152408778980196352 h v52 v68),trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · decide
  · decide
end A5.Pen.P14
