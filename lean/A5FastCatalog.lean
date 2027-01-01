import A5FastCatalogPage00
import A5FastCatalogPage01
import A5FastCatalogPage02
import A5FastCatalogPage03
import A5FastCatalogPage04
import A5FastCatalogPage05
import A5FastCatalogPage06
import A5FastCatalogPage07
import A5FastCatalogPage08
import A5FastCatalogPage09
import A5FastCatalogPage10
import A5FastCatalogPage11
import A5FastCatalogPage12
import A5FastCatalogPage13
import A5FastCatalogPage14
import A5FastCatalogPage15
import A5FastCatalogPage16
import A5FastCatalogPage17
import A5FastCatalogPage18
import A5FastCatalogPage19
import A5FastCatalogPage20
import A5FastCatalogPage21
import A5FastCatalogPage22
import A5FastCatalogPage23
import A5FastCatalogPage24
import A5FastCatalogPage25
import A5FastCatalogPage26
namespace A5.Interval.Seven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem tagChecked(i:Nat)(h:i<420):tagAt i=stamp (slots loops[i]!):=of_decide_eq_true ((segMerge (segMerge (segMerge (segMerge kt0 (segMerge kt16 kt32)) (segMerge kt48 (segMerge kt64 kt80))) (segMerge (segMerge kt96 (segMerge kt112 kt128)) (segMerge (segMerge kt144 kt160) (segMerge kt176 kt192)))) (segMerge (segMerge (segMerge kt208 (segMerge kt224 kt240)) (segMerge (segMerge kt256 kt272) (segMerge kt288 kt304))) (segMerge (segMerge kt320 (segMerge kt336 kt352)) (segMerge (segMerge kt368 kt384) (segMerge kt400 kt416))))) i (Nat.zero_le _) h)
theorem fastRep (h:Hex)(nd:(vertices h).Nodup)(g:quick h=true):stamp (slots (chosen h))=stamp (slots h):=by
  have p:tagAt (hint (stamp (slots h)))=stamp (slots h):=by simpa [quick,nd] using g
  have hlt:hint (stamp (slots h))<420:=Nat.mod_lt _ (by decide)
  exact (tagChecked (hint (stamp (slots h))) hlt).symm.trans p
end A5.Interval.Seven
