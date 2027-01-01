import A5FastCatalogDefs
namespace A5.Interval.Seven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem kt288:Segment (fun j=>decide (tagAt j=stamp (slots loops[j]!))) 288 304:=segChecked (a:=288) (c:=16) (by decide +kernel)
end A5.Interval.Seven
