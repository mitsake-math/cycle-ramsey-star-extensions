import A5BridgePieces
namespace A5.Components
theorem typedJoin{V:Type}[DecidableEq V](u:List V)(p:List (V×V))(e:V×V)(r:List (V×V))(l s:Nat)
    (a:bCount u p r=l)(b:bCount u (p++[e]) r=s):bCount u p (e::r)=l+s:=
  (bBranch u p e r).trans (congr (congrArg Nat.add a) b)
end A5.Components
