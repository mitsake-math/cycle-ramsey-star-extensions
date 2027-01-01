import A5BridgeSmallCard
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
def bCount(u:List V)(pre:List (V×V))(rem:List (V×V)):Nat:=
    ((powers rem).map (fun v=>if testB u (pre++v) then 1 else 0)).sum
private theorem sAppend(l r:List Nat):(l++r).sum=l.sum+r.sum:=by induction l with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
theorem bBranch(u:List V)(pre:List (V×V))(e:V×V)(rem):
    bCount u pre (e::rem)=bCount u pre rem+bCount u (pre++[e]) rem:=by simp [bCount,powers,sAppend,List.map_map,Function.comp_def]
theorem bRoot(j:Nat):ordinaryB j=bCount (List.finRange j) [] (edges (List.finRange j)):=by
  rw [bFiniteCorrect];unfold bFinite bCount bChoices;simp only [List.nil_append]
  have ar{A:Type}(l:List A)(p:A→Bool):(l.filter p).length=(l.map (fun x=>if p x then 1 else 0)).sum:=by
    induction l with|nil=>rfl|cons a t ih=>cases eq:p a <;> simp [eq,ih,Nat.add_comm]
  exact ar _ _
end A5.Components
