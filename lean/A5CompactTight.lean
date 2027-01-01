import A5SkipOre
import A5CompactSmall
namespace A5
variable {V:Type} [DecidableEq V]
noncomputable def skipSum {G:Graph V} {U:List V} (c:Cycle (OnSet G U) U.length) (a:V):Nat:=
  degOn G a U+degOn G (iterateStep c.next a (U.length-2)) U

omit [DecidableEq V] in
theorem skipDegreeTransport {G:Graph V} {U:List V} (c:Cycle (OnSet G U) U.length) {a:V} (ma:a∈c.s):
    degOn (OnSet G U) a c.s=degOn G a U:=by
  have p:c.s.Perm U:=permSameLength c.nd (fun t mt=>(c.edge t mt).1) c.len
  rw [degPerm _ _ p,degreeInduced (p.mem_iff.mp ma)]

omit [DecidableEq V] in
theorem someNearSkip {G:Graph V} (sg:Simple G) {U:List V} (c:Cycle (OnSet G U) U.length)
    (big:4≤U.length) (dense:(U.length-1)*(U.length-1)+4<4*edgeCount G U):
    ∃a,a∈c.s ∧ U.length-1≤skipSum c a:=by
  classical
  let N:=U.length
  let d (t:V):=degOn G t U
  let f (t:V):=iterateStep c.next t (U.length-2)
  have p:c.s.Perm U:=permSameLength c.nd (fun t mt=>(c.edge t mt).1) c.len
  obtain ⟨inside,inj⟩:=shiftPreserves c (U.length-2)
  have nd:(c.s.map f).Nodup:=List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun ma mb ne e=>ne (inj _ ma _ mb e)) c.nd)
  have perm:(c.s.map f).Perm c.s:=permSameLength nd (by
    intro w mw;obtain ⟨t,m,rfl⟩:=List.mem_map.mp mw;exact inside t m) (by simp)
  have sumShift:sumOn c.s (fun t=>d (f t))=sumOn c.s d:=by simpa [sumOn,List.map_map,Function.comp_def] using sumPerm perm d
  have h:=handshake G sg U
  have base:sumOn c.s d=2*edgeCount G U:=(sumPerm p d).trans h
  apply Classical.byContradiction;intro none
  have bound:=sumConstantLe c.s (fun t=>d t+d (f t)) (U.length-2) (by
    intro t m;have no:¬(U.length-1≤skipSum c t):=fun e=>none ⟨t,m,e⟩
    change ¬(U.length-1≤d t+d (f t)) at no;change d t+d (f t)≤U.length-2;omega)
  rw [sumAdd,sumShift,base,c.len] at bound
  have eq:U.length=U.length-2+2:=by omega
  have eq1:U.length-1=U.length-2+1:=by omega
  rw [eq1,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at dense
  have prod:U.length*(U.length-2)=(U.length-2)*(U.length-2)+2*(U.length-2):=by
    calc _=(U.length-2+2)*(U.length-2):=congrArg (·*(U.length-2)) eq
         _=_:=Nat.add_mul .. 
  rw [prod] at bound;omega

def TightSkipInput (V:Type) [DecidableEq V] := ∀ (G:Graph V) (U:List V),Simple G → U.Nodup →
  15≤U.length → ¬BipartiteOn (OnSet G U) → (U.length-1)*(U.length-1)+4<4*edgeCount G U →
  ∀c:Cycle (OnSet G U) U.length, (∀a,a∈c.s → skipSum c a≤U.length) →
    (∃a,a∈c.s ∧ U.length-1≤skipSum c a) → Nonempty (Cycle (OnSet G U) (U.length-1))
theorem penultimateFromTightSkip (I:TightSkipInput V):DensePenultimateInput V:=by
  classical
  intro G U sg nu min non dense ham
  obtain ⟨c⟩:=ham
  by_cases small:U.length≤14
  · exact penultimateFourteenLocal sg nu min non dense c small
  by_cases heavy:∃a,a∈c.s ∧ U.length+1≤skipSum c a
  · obtain ⟨a,ma,hi⟩:=heavy
    apply skipOreClose (simpleOnSet sg U) c min a ma
    rwa [skipDegreeTransport c ma,skipDegreeTransport c (traceInside c ma _)]
  exact I G U sg nu (by omega) non dense c
    (fun a ma=>by have h:¬(U.length+1≤skipSum c a):=fun hi=>heavy ⟨a,ma,hi⟩;omega)
    (someNearSkip sg c min dense)
#print axioms someNearSkip
#print axioms penultimateFourteenLocal
#print axioms penultimateFromTightSkip
end A5

