import A5FastCatalogDefs
namespace A5.Interval.Seven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem kt112:Segment (fun j=>decide (tagAt j=stamp (slots loops[j]!))) 112 128:=segChecked (a:=112) (c:=16) (by decide +kernel)
end A5.Interval.Seven
