import A5RankRecurrence
namespace A5.Components
open TCount ColourWords
noncomputable def countS {A:Type}(L:List A)(P:A→Prop):Nat:=by classical exact (L.filter (fun x=>decide (P x))).length
theorem countSplit{A:Type}(L:List A)(P Q:A→Prop)(dis:∀x,x∈L→P x→¬Q x):
    countS L (fun x=>P x ∨ Q x)=countS L P+countS L Q:=by
  classical induction L with
  | nil=>rfl
  | cons a l ih=>
    have d:=dis a List.mem_cons_self
    have t:=ih (fun x m=>dis x (List.mem_cons_of_mem _ m))
    by_cases p:P a <;> by_cases q:Q a <;> simp_all [countS,p,q,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
theorem countEq{A:Type}(L:List A)(P Q:A→Prop)(same:∀x,x∈L→(P x ↔ Q x)):countS L P=countS L Q:=by
  classical induction L with
  | nil=>rfl
  | cons a l ih=>
    have t:=ih (fun x m=>same x (List.mem_cons_of_mem _ m))
    have z:=same a List.mem_cons_self
    by_cases p:P a <;> by_cases q:Q a <;> simp_all [countS,p,q,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
theorem countDiff{A:Type}(L:List A)(P Q:A→Prop)(sub:∀x,x∈L→Q x→P x):
    countS L (fun x=>P x ∧ ¬Q x)+countS L Q=countS L P:=by
  rw [←countSplit L _ Q (fun _ _ h=>h.2)];apply countEq;intro x m;have i:=sub x m;by_cases q:Q x <;> simp [q] at * <;> assumption
def lowNumber(N k:Nat):Nat:=((List.range k).map (rankG N)).sum
variable {V:Type} [DecidableEq V]
private theorem appendS (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
theorem lowCount {u:List V}(nd:u.Nodup)(k:Nat):countS (allGraphs u nd) (fun G=>graphRank G u<k)=lowNumber u.length k:=by
  induction k with
  | zero=>simp [countS,lowNumber]
  | succ k ih=>
    let A:=allGraphs u nd
    have eq:=countEq A (fun G=>graphRank G u<k+1) (fun G=>graphRank G u<k ∨ graphRank G u=k) (fun G _=>by omega)
    have sp:=countSplit A (fun G=>graphRank G u<k) (fun G=>graphRank G u=k) (fun G _ h=>by omega)
    have rc:countS A (fun G=>graphRank G u=k)=rankG u.length k:=by
      rw [←ordinaryRankCount nd k];unfold countS rankGraphs;apply congrArg List.length;apply List.filter_congr;intro G _;apply Bool.eq_iff_iff.mpr;simp
    rw [eq,sp,rc,ih];simp [lowNumber,List.range_succ,appendS]
theorem highCount(H:Host V){n k:Nat}(size:H.all.length=(n-1)+(k-1)):
    countS (allGraphs H.all H.nd) (fun G=>SmallSupport G (n-1))=topNumber H.all.length (k-1):=by
  classical
  let L:=allGraphs H.all H.nd;let A:=L.filter (fun G=>decide (SmallSupport G (n-1)))
  let B:=atMostSupport H.all (k-1)
  have eq(G:Graph V):G∈A ↔ G∈B:=by
    simp only [A,List.mem_filter,decide_eq_true_eq,B,supportLimitIff H.nd];rw [smallByKey H];constructor <;> rintro ⟨g,h⟩ <;> exact ⟨g,by omega⟩
  have na:A.Nodup:=(allGraphsSize H.nd).1.filter _
  obtain ⟨nb,sz⟩:=supportLimitCount H.nd (k-1)
  exact (Nat.le_antisymm (size_le na (fun x m=>(eq x).mp m)) (size_le nb (fun x m=>(eq x).mpr m))).trans sz
#print axioms lowCount
#print axioms highCount
end A5.Components
