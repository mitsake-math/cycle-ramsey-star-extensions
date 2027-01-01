import A5FastCatalogDefs
namespace A5.Interval.Seven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem kt416:Segment (fun j=>decide (tagAt j=stamp (slots loops[j]!))) 416 420:=segChecked (a:=416) (c:=4) (by decide +kernel)
end A5.Interval.Seven
