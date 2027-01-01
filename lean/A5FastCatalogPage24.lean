import A5FastCatalogDefs
namespace A5.Interval.Seven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem kt384:Segment (fun j=>decide (tagAt j=stamp (slots loops[j]!))) 384 400:=segChecked (a:=384) (c:=16) (by decide +kernel)
end A5.Interval.Seven
