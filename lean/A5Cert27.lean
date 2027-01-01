import A5Cert26
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c5433 (_x18 : ¬ p 2 7) (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1723 h h0 h2 _x15 _x18 _x22 t)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c891 h h0 h2 _x15 _x18 t _x11)
  exact c540 h _x3 _x2 _x8 h4 h1 h3
theorem c5434 (_x18 : p 2 7) (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 5 := fun t => c500 h _x2 _x1 _x9 t h2 _x18
  have h5 : p 1 7 := Classical.byContradiction (fun t => c1267 h h1 h3 _x10 t h0 h4)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c1603 h h1 h3 _x15 _x17 t h4)
  exact c640 h _x6 _x2 _x18 h5 _x9 h6
theorem c5435 (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5431 h t _x15 _x25 _x9 _x26 _x17 _x3 _x2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c759 h h1 h3 h4 t _x17 _x26)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c687 h h1 t h4 _x15 _x17 _x26)
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5432 h t h6 h4 _x15 _x25 _x9 _x17 _x3 _x2)
  have h8 : ¬ p 2 7 := fun t => c5434 h t h7 h6 h4 _x15 _x9 _x17 _x3 _x2
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1723 h h1 h3 _x15 h8 h0 t)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c5433 h h8 t h5 _x15 h0 _x3 _x2)
  have h11 : ¬ p 1 7 := fun t => c540 h _x3 _x2 h5 t h2 h9
  have h12 : ¬ p 3 6 := fun t => c414 h h7 _x2 h5 h10 h9 t
  exact c2325 h h11 h4 _x15 _x17 h12 h0
theorem c5436 (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5435 h t _x25 _x9 _x26 _x17 _x3 _x2)
  have h5 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h4 _x25 t _x9
  have h6 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h4 _x25 h2 t
  have h7 : p 1 4 := Classical.byContradiction (fun t => c1267 h h1 h3 t h5 h0 h6)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c2365 h h5 t _x17 _x26 h6 h0)
  have h9 : ¬ p 2 7 := fun t => c324 h _x3 _x2 t _x25 h7 _x9
  have h10 : ¬ p 0 7 := fun t => c326 h t _x3 _x9 h8 h4 _x25
  have h11 : p 0 6 := Classical.byContradiction (fun t => c1875 h t h1 h6 h0 h9 _x17)
  have h12 : p 3 6 := Classical.byContradiction (fun t => c1873 h h10 h1 h6 t _x17 h9)
  exact c190 h h11 _x2 h4 h7 _x9 h12
theorem c5437 (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 4 7 := fun t => c5436 h t _x9 _x26 _x17 _x3 _x2
  have h4 : p 2 7 := Classical.byContradiction (fun t => c1937 h h1 h2 h3 t _x17 _x26)
  have h5 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h4 h0 t _x9
  have h6 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2607 h _x17 _x15 h3 h6 t _x26)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c705 h h2 t h5 _x26 _x17 _x15)
  exact c500 h _x2 h8 _x9 h7 h0 h4
theorem c5438 (_x10 : p 1 4) (_x15 : p 2 4) (_x18 : p 2 7) (_x21 : p 3 6) (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 1 5 := fun t => c564 h _x3 _x2 _x18 h0 t _x9
  have h2 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 _x15 _x18
  have h3 : ¬ p 1 6 := fun t => c192 h _x3 _x2 _x15 _x10 t _x21
  have h4 : ¬ p 3 5 := fun t => c2236 h _x10 _x9 t h0 _x18 _x15
  have h5 : ¬ p 0 6 := fun t => c190 h t _x2 _x15 _x10 _x9 _x21
  exact c1431 h h2 h5 h3 h1 h4 _x22
theorem c5439 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c5436 h t _x9 _x26 _x17 _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c2009 h h1 h3 h4 h0 t _x26)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c1937 h h1 h3 h4 t _x17 _x26)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5437 h t _x9 _x26 _x17 _x3 _x2)
  have h8 : ¬ p 1 4 := fun t => c5438 h t h7 h6 h5 _x9 h0 _x3 _x2
  have h9 : p 1 2 := Classical.byContradiction (fun t => c759 h h1 h3 h8 t _x17 _x26)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5410 h t _x26 h8 h4 _x9 _x17 _x3 _x2)
  have h11 : ¬ p 4 6 := fun t => c206 h h10 _x3 _x9 h9 h7 t
  have h12 : ¬ p 3 5 := fun t => c1846 h h10 _x2 h6 h2 t h5
  have h13 : ¬ p 1 7 := fun t => c640 h h10 _x2 h6 t _x9 h5
  exact c2533 h h13 h8 h11 _x26 h12 h0
theorem c5440 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x22 : ¬ p 3 7) (_x5 : ¬ p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1723 h _x5 _x4 _x15 _x18 _x22 t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c261 h _x4 t _x9 _x22 _x18 _x15)
  exact c1200 h _x3 h1 _x10 _x25 _x27 h0
theorem c5441 (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c115 h _x5 _x4 _x15 t _x9 _x11)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c705 h _x4 t _x11 _x26 _x17 _x15)
  exact c274 h _x3 h1 _x10 _x25 _x18 h0
theorem c5442 (_x20 : ¬ p 3 5) (_x6 : ¬ p 0 6) (_x11 : p 1 5) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c113 h _x5 _x4 _x15 t _x9 _x20)
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1627 h _x6 _x5 _x20 t _x15 _x17)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c1597 h _x6 _x4 _x15 t _x20 _x26)
  exact c2164 h _x11 h0 h2 h1 _x25 _x27
theorem c5443 (_x20 : p 3 5) (_x11 : p 1 5) (_x18 : p 2 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 2 3 := fun t => c2266 h _x11 _x10 _x25 _x18 t _x20
  have h2 : ¬ p 0 7 := fun t => c1246 h t _x3 _x20 _x11 _x10 _x25
  have h3 : ¬ p 4 5 := fun t => c1676 h _x3 _x2 _x18 _x25 t _x20
  exact c1749 h h2 h0 h3 _x15 h1 _x22
theorem c5444 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5439 h t _x26 _x17 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5440 h t _x10 _x15 _x25 h0 h1 h2 h3 h4 _x3)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5441 h t h5 _x10 _x15 _x25 h0 _x26 _x17 h2 h4 _x3)
  have h7 : ¬ p 3 5 := fun t => c5443 h t h6 h5 _x10 _x15 _x25 h1 _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1603 h h2 h4 _x15 _x17 t h7)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5442 h h7 t h6 _x15 _x25 h0 _x26 _x17 h2 h3 h4)
  have h10 : ¬ p 4 6 := fun t => c1776 h _x3 _x2 h5 _x25 t h8
  have h11 : ¬ p 1 6 := fun t => c956 h h9 _x2 h5 _x25 _x10 t
  exact c1161 h h2 h4 h10 h11 h0 h7
theorem c5445 (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5439 h t _x26 _x17 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 4 := fun t => c5444 h t _x15 _x25 _x26 _x17 _x3 _x2
  have h6 : p 1 2 := Classical.byContradiction (fun t => c759 h h2 h4 h5 t _x17 _x26)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c687 h h2 t h5 _x15 _x17 _x26)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c2115 h h5 h0 t _x26 _x17 _x15)
  have h9 : ¬ p 2 7 := fun t => c492 h _x3 h7 h6 t h3 h8
  have h10 : ¬ p 1 7 := fun t => c540 h _x3 _x2 h6 t h3 h8
  have h11 : p 4 6 := Classical.byContradiction (fun t => c2321 h h5 h0 h1 h9 _x17 t)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c959 h t h4 h5 h10 h9 _x17)
  exact c1976 h h12 _x3 h8 h3 _x25 h11
theorem c5446 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5445 h t _x25 _x26 _x17 _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h1 _x25 h0 t
  have h3 : ¬ p 1 3 := fun t => c5439 h t _x26 _x17 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c2393 h t h3 h4 _x18 _x17 _x26)
  have h7 : p 1 7 := Classical.byContradiction (fun t => c4002 h h3 _x18 _x17 t h1 h4 _x10 _x26 _x3 _x2)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1875 h t h5 h2 h4 _x18 _x17)
  have h9 : ¬ p 0 7 := fun t => c854 h t _x2 h1 _x10 h6 h0
  have h10 : ¬ p 1 6 := fun t => c944 h h8 _x2 h1 _x25 h7 t
  exact c1421 h h9 h5 _x26 h10 h3 h4
theorem c5447 (_x11 : ¬ p 1 5) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c471 h _x6 _x5 _x11 _x9 t _x17)
  exact c334 h h0 _x3 h1 _x8 _x10 _x25
theorem c5448 (_x11 : p 1 5) (_x18 : p 2 7) (_x10 : p 1 4) (_x20 : ¬ p 3 5) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 0 7 := fun t => c854 h t _x2 _x15 _x10 _x11 h1
  have h4 : p 1 6 := Classical.byContradiction (fun t => c1421 h h3 h0 _x26 t _x9 _x22)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2005 h h3 h2 t _x26 _x20 _x22)
  exact c2482 h h4 _x11 h1 _x18 _x15 h5
theorem c5449 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x20 : ¬ p 3 5) (_x25 : p 4 7) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c477 h _x6 _x5 _x20 _x9 t _x17)
  exact c5447 h _x11 h0 _x6 _x10 _x25 _x9 _x26 _x22 _x17 _x5 _x3
theorem c5450 (_x10 : p 1 4) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5445 h t _x25 _x26 _x17 _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h1 _x25 h0 t
  have h3 : ¬ p 1 3 := fun t => c5439 h t _x26 _x17 _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5446 h t _x10 _x25 _x26 _x17 _x3 _x2)
  have h8 : ¬ p 1 5 := fun t => c5448 h t h7 _x10 h2 h1 h3 _x26 h4 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5449 h t h8 _x10 h2 _x25 h3 _x26 h4 _x17 h5 _x3)
  have h10 : ¬ p 1 6 := fun t => c956 h h9 _x2 h7 _x25 _x10 t
  have h11 : p 0 7 := Classical.byContradiction (fun t => c1421 h t h5 _x26 h10 h3 h4)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1151 h h5 h6 t h3 h10 _x26)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1161 h h5 h6 t h10 h3 h2)
  have h14 : ¬ p 1 7 := fun t => c320 h _x3 _x2 h7 t _x10 h12
  have h15 : ¬ p 2 3 := fun t => c1824 h h11 h9 h13 h12 t h7
  exact c2405 h h14 h8 _x26 _x17 h15 h4
theorem c5451 (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5439 h t _x26 _x17 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5445 h t _x25 _x26 _x17 _x3 _x2)
  have h6 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h5 _x25 h3 t
  have h7 : ¬ p 1 4 := fun t => c5450 h t _x25 _x26 _x17 _x3 _x2
  have h8 : p 1 2 := Classical.byContradiction (fun t => c759 h h2 h4 h7 t _x17 _x26)
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1267 h h2 h4 h7 t h1 h6)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1141 h t h4 h7 h0 h6 _x26)
  have h11 : ¬ p 1 6 := fun t => c944 h h10 _x2 h5 _x25 h9 t
  have h12 : ¬ p 3 4 := fun t => c300 h _x3 _x2 h8 h9 _x25 t
  exact c1151 h h2 h4 h12 h0 h11 _x26
theorem c5452 (_x15 : ¬ p 2 4) (_x21 : p 3 6) (_x11 : p 1 5) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : p 1 6 := Classical.byContradiction (fun t => c2323 h t _x9 _x22 _x25 _x15 _x17)
  have h1 : p 0 7 := Classical.byContradiction (fun t => c1949 h t _x5 _x26 _x17 _x15 _x25)
  exact c1402 h h1 _x3 _x21 h0 _x11 _x27
theorem c5453 (_x10 : p 1 4) (_x11 : p 1 5) (_x2 : p 0 2) (_x18 : p 2 7) (_x15 : p 2 4) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x3 : p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c5448 h _x11 _x18 _x10 t _x15 _x9 _x26 _x22 _x3 _x2)
  exact c72 h _x3 _x2 _x15 _x10 _x11 h0
theorem c5454 (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x18 : p 2 7) (_x21 : p 3 6) (_x25 : ¬ p 4 7) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x22 : ¬ p 3 7) (_x27 : p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c2007 h _x6 _x4 _x25 _x22 t _x26)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c1355 h _x6 _x4 _x25 _x22 _x9 t)
  exact c2374 h h1 _x8 _x18 _x27 h0 _x21
theorem c5455 (_x26 : ¬ p 5 6) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5439 h t _x26 _x17 _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c5451 h t _x26 _x17 _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1283 h h1 h3 h5 h0 h4 t)
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2009 h h1 h3 h5 h0 t _x26)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1937 h h1 h3 h5 t _x17 _x26)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c5452 h t h7 h6 h5 h4 _x26 h0 _x17 h1 h2 _x3)
  have h10 : ¬ p 1 4 := fun t => c5453 h t h6 _x2 h8 h9 h4 _x26 h0 _x3
  have h11 : p 1 2 := Classical.byContradiction (fun t => c759 h h1 h3 h10 t _x17 _x26)
  have h12 : p 0 6 := Classical.byContradiction (fun t => c5454 h t h11 h8 h7 h5 h4 _x26 h0 h2 h3)
  have h13 : ¬ p 3 5 := fun t => c1846 h h12 _x2 h8 h2 t h7
  have h14 : ¬ p 1 6 := fun t => c1028 h h12 _x2 h8 h2 h6 t
  exact c2535 h h14 h10 h5 h0 h13 _x26
theorem c5456 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h3 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c771 h h4 h5 _x15 _x17 t _x11)
  have h7 : ¬ p 2 5 := fun t => c436 h _x3 _x2 t h1 h6 _x9
  have h8 : ¬ p 0 7 := fun t => c1394 h t _x3 _x9 h6 h1 h0
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1739 h h4 h5 h2 h3 t h7)
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1721 h h8 h5 _x15 h7 t h3)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c817 h h8 t _x11 h7 _x15 h2)
  exact c408 h _x2 h11 h6 h1 h10 h9
theorem c5457 (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1723 h h0 h2 _x15 _x18 h1 t)
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c3393 h t h5 h4
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h2 h6 h1 t _x17)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1803 h _x6 h2 t h1 _x18 _x17)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1947 h _x6 h0 t h6 _x18 _x17)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1799 h _x6 h2 _x15 _x18 h1 t)
  have h11 : ¬ p 1 7 := fun t => c2522 h t _x10 h8 h10 h5 h4
  have h12 : ¬ p 0 1 := fun t => c36 h _x2 t _x10 h9 h3 h7
  exact c933 h _x6 h12 h11 h6 _x15 _x17
theorem c5458 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c5456 h t _x15 _x9 _x17 _x3 _x2)
  have h5 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h3 h4 _x9
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1723 h h0 h2 _x15 h5 h1 t)
  have h7 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c5457 h t _x10 h5 _x15 _x17 _x3 _x2)
  have h9 : ¬ p 1 7 := fun t => c1396 h h8 _x3 _x9 t h3 h7
  have h10 : ¬ p 1 2 := fun t => c410 h h8 _x2 t _x9 h6 h7
  have h11 : ¬ p 3 4 := fun t => c1118 h h8 _x3 t _x10 h4 h7
  have h12 : ¬ p 4 6 := fun t => c1126 h h8 _x3 h6 h4 _x10 t
  exact c2293 h h9 h10 _x17 h12 h11 h1
theorem c5459 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5458 h t _x15 _x9 _x17 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c5456 h t _x15 _x9 _x17 _x3 _x2)
  have h3 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h1 h2 _x9
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c3393 h t h4 h1
  have h6 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 4 5 := Classical.byContradiction (fun t => c5412 h _x6 h4 h0 t h5 _x9 _x17 _x3 _x2)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1803 h _x6 h7 t h6 h3 _x17)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c959 h _x6 h7 h0 t h3 _x17)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c919 h _x6 t h0 h5 h3 _x17)
  exact c1224 h _x3 h11 h10 h1 h8 h9
theorem c5460 (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h3 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5456 h t _x15 _x9 _x17 _x3 _x2)
  have h7 : ¬ p 2 7 := fun t => c564 h _x3 _x2 t h0 h6 _x9
  have h8 : ¬ p 1 4 := fun t => c5458 h t _x15 _x9 _x17 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5459 h t _x15 _x9 _x17 _x3 _x2)
  have h10 : ¬ p 1 7 := fun t => c1396 h h9 _x3 _x9 t h0 h1
  have h11 : ¬ p 2 3 := fun t => c422 h h9 _x2 t _x9 h6 h1
  have h12 : p 2 5 := Classical.byContradiction (fun t => c883 h h4 h5 h8 h10 h7 t)
  have h13 : p 1 6 := Classical.byContradiction (fun t => c2339 h t h8 h2 h3 h11 _x17)
  exact c436 h _x3 _x2 h12 h1 h13 _x9
theorem c5461 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x9 : p 1 3) (_x25 : ¬ p 4 7) (_x22 : ¬ p 3 7) (_x17 : ¬ p 2 6) (_x5 : ¬ p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 _x4 _x25 _x22 t _x17)
  have h1 : p 4 5 := Classical.byContradiction (fun t => c1947 h _x6 _x5 t _x25 _x18 _x17)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1031 h _x6 _x5 _x11 t _x18 _x17)
  exact c2210 h h2 _x9 h0 _x15 h1 _x27
theorem c5462 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5460 h t _x9 _x17 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 3 6 := fun t => c3600 h h0 _x17 _x10 _x3 _x2 t _x18 _x11 h3 h2
  have h8 : p 1 2 := Classical.byContradiction (fun t => c899 h h5 h6 h3 _x18 t _x11)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5461 h t _x11 _x18 h0 _x9 h3 h4 _x17 h5 h1 h6)
  have h10 : ¬ p 1 7 := fun t => c1396 h h9 _x3 _x9 t h1 h2
  have h11 : ¬ p 3 5 := fun t => c410 h h9 _x2 h8 _x9 t h2
  exact c2401 h h10 _x11 h11 h7 _x17 _x18
theorem c5463 (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5460 h t _x9 _x17 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h3 : ¬ p 4 7 := fun t => c3393 h t h2 h1
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c5462 h t _x18 _x10 _x9 _x17 _x3 _x2)
  have h6 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h0 t h5 _x9
  have h7 : ¬ p 0 6 := fun t => c734 h t _x2 h0 _x10 h5 h2
  exact c1947 h h7 h4 h6 h3 _x18 _x17
theorem c5464 (_x10 : p 1 4) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5460 h t _x9 _x17 _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h2 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5463 h t _x10 _x9 _x17 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h5 h4 t _x9
  have h7 : ¬ p 3 6 := fun t => c1848 h _x3 _x2 h5 h4 h1 t
  have h8 : ¬ p 0 7 := fun t => c330 h t _x3 _x9 _x10 h0 h5
  have h9 : ¬ p 1 6 := fun t => c2452 h t _x10 h0 h5 h4 h1
  exact c1413 h h8 h3 h6 h9 h7 h2
theorem c5465 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5464 h t _x9 _x17 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5460 h t _x9 _x17 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h5 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 1 2 := Classical.byContradiction (fun t => c899 h h6 h7 h4 _x18 t _x11)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5461 h t _x11 _x18 h1 _x9 h4 h5 _x17 h6 h2 h7)
  have h10 : p 2 5 := Classical.byContradiction (fun t => c5113 h _x18 _x11 t h1 h0 h6 h5 _x9 h7 _x2)
  exact c446 h h9 _x3 _x9 h8 h10 h3
theorem c5466 (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5464 h t _x9 _x17 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5460 h t _x9 _x17 _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h4 : ¬ p 4 7 := fun t => c3393 h t h3 h2
  have h5 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h6 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c5465 h t _x18 _x9 _x17 _x3 _x2)
  have h9 : ¬ p 4 5 := fun t => c76 h _x3 _x2 h1 t h8 _x9
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1947 h t h6 h9 h4 _x18 _x17)
  have h11 : ¬ p 1 7 := fun t => c1396 h h10 _x3 _x9 t h2 h3
  have h12 : ¬ p 2 3 := fun t => c422 h h10 _x2 t _x9 h8 h3
  have h13 : p 3 5 := Classical.byContradiction (fun t => c1267 h h6 h7 h0 h11 h5 t)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c2333 h h11 h0 t _x17 h12 h5)
  exact c1536 h _x3 _x2 h1 h14 h3 h13
theorem c5467 (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c5466 h t _x9 _x17 _x3 _x2)
  have h3 : ¬ p 3 6 := fun t => c1848 h _x3 _x2 h2 h1 h0 t
  have h4 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h2 h1 t _x9
  have h5 : ¬ p 1 4 := fun t => c5464 h t _x9 _x17 _x3 _x2
  have h6 : p 2 4 := Classical.byContradiction (fun t => c5460 h t _x9 _x17 _x3 _x2)
  have h7 : ¬ p 4 7 := fun t => c3393 h t h0 h1
  have h8 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h9 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h10 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h11 : p 2 3 := Classical.byContradiction (fun t => c1811 h _x6 h10 h7 h8 t _x17)
  have h12 : p 4 5 := Classical.byContradiction (fun t => c5412 h _x6 h0 h5 t h7 _x9 _x17 _x3 _x2)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1415 h _x6 h9 h4 t h8 h3)
  exact c2210 h h13 _x9 h11 h6 h12 h1
theorem c5468 (_x9 : p 1 3) (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h2 : ¬ p 4 7 := fun t => c3393 h t h1 h0
  have h3 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 4 := fun t => c5464 h t _x9 _x17 _x3 _x2
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5466 h t _x9 _x17 _x3 _x2)
  have h8 : ¬ p 3 6 := fun t => c1848 h _x3 _x2 h7 h0 h1 t
  have h9 : p 1 2 := Classical.byContradiction (fun t => c2291 h h6 t _x17 h8 h3 h2)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5467 h t _x9 _x17 _x3 _x2)
  have h11 : ¬ p 1 7 := fun t => c1396 h h10 _x3 _x9 t h0 h1
  have h12 : ¬ p 3 5 := fun t => c410 h h10 _x2 h9 _x9 t h1
  exact c1267 h h4 h5 h6 h11 h3 h12
theorem c5469 (_x17 : ¬ p 2 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 3 7 := fun t => c5430 h t _x17 _x3 _x2
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5455 h t _x17 _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c3393 h t h4 h1
  have h6 : ¬ p 1 3 := fun t => c5468 h t _x17 _x3 _x2
  have h7 : ¬ p 1 5 := fun t => c3592 h t h6 h4 h1
  exact c1283 h h0 h2 h5 h3 h6 h7
theorem c5470 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 h0 t _x25 _x22
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 7 := fun t => c324 h _x3 _x2 t _x25 _x10 _x9
  have h5 : ¬ p 1 2 := fun t => c296 h _x3 _x2 t _x10 _x25 _x22
  have h6 : p 0 7 := Classical.byContradiction (fun t => c1951 h t h2 _x26 h1 _x15 h4)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c767 h h2 h3 _x15 h5 t _x26)
  exact c634 h h6 _x2 h0 h7 _x9 _x22
theorem c5471 (_x7 : p 0 7) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 6 := fun t => c634 h _x7 _x2 h0 t _x9 _x22
  have h5 : p 1 2 := Classical.byContradiction (fun t => c767 h h1 h3 _x15 t h4 _x26)
  have h6 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h5 t h2 _x22
  have h7 : ¬ p 0 6 := fun t => c666 h _x7 t h0 h5 _x9 _x22
  have h8 : ¬ p 3 5 := fun t => c530 h _x7 _x2 h5 _x9 t h2
  have h9 : ¬ p 3 4 := fun t => c290 h _x7 _x2 h5 _x9 t _x25
  exact c1153 h h7 h3 h9 h8 h6 h4
theorem c5472 (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 h0 t _x25 _x22
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 1 4 := fun t => c5470 h t _x15 _x25 _x22 _x9 _x26 _x3 _x2
  have h5 : ¬ p 0 7 := fun t => c5471 h t _x15 _x25 _x22 _x9 _x26 _x3 _x2
  have h6 : p 1 7 := Classical.byContradiction (fun t => c1495 h h5 h2 _x26 h1 h4 t)
  have h7 : p 2 7 := Classical.byContradiction (fun t => c1951 h h5 h2 _x26 h1 _x15 t)
  have h8 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h3 h6 _x9
  have h9 : ¬ p 1 6 := fun t => c636 h _x3 _x2 h0 t h6 _x22
  have h10 : ¬ p 0 6 := fun t => c648 h t _x3 _x9 h6 h7 h0
  exact c787 h h10 h2 h8 _x15 h4 h9
theorem c5473 (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 h0 t _x25 _x22
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5472 h t _x25 _x22 _x9 _x26 _x3 _x2)
  have h6 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h5 t h2 _x22
  have h7 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h5 _x25 t _x9
  have h8 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h5
  have h9 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h5 _x25 h2 t
  have h10 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h5 h0
  have h11 : p 3 6 := Classical.byContradiction (fun t => c1095 h h3 h8 h10 t h9 h6)
  have h12 : p 3 4 := Classical.byContradiction (fun t => c1097 h h1 h8 h10 h4 t h9)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1469 h t h3 h6 _x26 h10 h7)
  exact c1762 h h13 _x2 h0 h11 h12 _x25
theorem c5474 (_x18 : ¬ p 2 7) (_x24 : ¬ p 4 6) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5473 h t _x22 _x9 _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1951 h t h2 _x26 _x24 _x15 _x18)
  have h6 : ¬ p 1 6 := fun t => c634 h h5 _x2 h1 t _x9 _x22
  have h7 : p 1 2 := Classical.byContradiction (fun t => c767 h h2 h4 _x15 t h6 _x26)
  have h8 : ¬ p 1 5 := fun t => c536 h _x3 _x2 h7 t h3 _x22
  have h9 : ¬ p 2 5 := fun t => c566 h h5 _x3 _x9 h7 t h3
  exact c2471 h h6 h8 h9 _x18 h0 _x24
theorem c5475 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5473 h t _x22 _x9 _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1479 h _x6 h3 h0 t _x11 _x26)
  have h5 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h2 h4 _x9
  have h6 : ¬ p 1 6 := fun t => c636 h _x3 _x2 h1 t h4 _x22
  exact c769 h _x6 h3 _x15 h5 _x11 h6
theorem c5476 (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 1 5 := fun t => c564 h _x3 _x2 _x18 h1 t _x9
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5475 h t h3 _x15 _x22 _x9 _x26 _x3 _x2)
  have h5 : ¬ p 2 5 := fun t => c1868 h h4 _x3 _x22 h1 t h0
  have h6 : ¬ p 0 1 := fun t => c608 h h4 t _x9 _x22 _x18 h0
  have h7 : ¬ p 1 6 := fun t => c644 h h4 _x2 _x18 _x22 _x9 t
  exact c717 h h2 h6 h7 _x26 h5 _x15
theorem c5477 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 2 7 := fun t => c5476 h t _x15 _x22 _x9 _x26 _x3 _x2
  have h2 : p 4 6 := Classical.byContradiction (fun t => c5474 h h1 t _x15 _x22 _x9 _x26 _x3 _x2)
  have h3 : ¬ p 1 4 := fun t => c204 h _x3 _x2 h0 h2 t _x9
  have h4 : ¬ p 4 7 := fun t => c5473 h t _x22 _x9 _x26 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 0 7 := Classical.byContradiction (fun t => c903 h t h5 _x11 h3 _x15 h1)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c899 h h5 h6 h4 h1 t _x11)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5475 h t _x11 _x15 _x22 _x9 _x26 _x3 _x2)
  exact c666 h h7 h9 h0 h8 _x9 _x22
theorem c5478 (_x15 : ¬ p 2 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 7 := fun t => c5476 h t _x15 _x22 _x9 _x26 _x3 _x2
  have h5 : p 4 6 := Classical.byContradiction (fun t => c5474 h h4 t _x15 _x22 _x9 _x26 _x3 _x2)
  have h6 : ¬ p 1 4 := fun t => c204 h _x3 _x2 h0 h5 t _x9
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5477 h t _x15 _x22 _x9 _x26 _x3 _x2)
  have h8 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h7 h2 _x22
  have h9 : p 1 6 := Classical.byContradiction (fun t => c767 h h1 h3 _x15 h8 t _x26)
  have h10 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h0 h9 t _x22
  have h11 : ¬ p 2 5 := fun t => c2396 h h9 _x9 _x22 h2 t h0
  exact c883 h h1 h3 h6 h10 h4 h11
theorem c5479 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x15 : p 2 4) (_x25 : ¬ p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 _x15 _x17
  have h1 : ¬ p 2 5 := fun t => c2244 h _x10 _x9 _x22 _x27 t _x15
  exact c1935 h h0 _x4 _x25 _x18 h1 _x26
theorem c5480 (_x6 : ¬ p 0 6) (_x8 : p 1 2) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1509 h t _x6 _x26 _x11 _x10 _x25)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c1935 h _x6 _x4 _x25 _x18 t _x26)
  exact c566 h h0 _x3 _x9 _x8 h1 _x27
theorem c5481 (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x25 : ¬ p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x17 : p 2 6) (_x5 : ¬ p 0 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c899 h _x5 _x4 _x25 _x18 t _x11)
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5480 h t h0 _x11 _x10 _x18 _x25 _x9 _x26 _x27 _x4 _x3)
  have h2 : ¬ p 2 5 := fun t => c1868 h h1 _x3 _x22 _x27 t _x17
  have h3 : ¬ p 1 7 := fun t => c658 h h1 _x3 _x22 t h0 _x17
  exact c883 h _x5 _x4 _x10 h3 _x18 h2
theorem c5482 (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5478 h t _x22 _x9 _x26 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 4 7 := fun t => c5473 h t _x22 _x9 _x26 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 1 4 := fun t => c5479 h t _x18 h1 h3 _x22 _x9 _x26 h4 h0 h6 _x3
  have h8 : p 1 5 := Classical.byContradiction (fun t => c5481 h t h7 _x18 h3 _x22 _x9 _x26 h4 h5 h0 h6 _x3)
  have h9 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t h8 h0 _x22
  have h10 : p 1 6 := Classical.byContradiction (fun t => c2441 h t h9 _x18 h3 h2 _x26)
  have h11 : p 0 7 := Classical.byContradiction (fun t => c909 h t h5 h2 h7 h9 _x18)
  exact c1018 h h11 _x2 h4 h10 h8 h0
theorem c5483 (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x15 : p 2 4) (_x22 : p 3 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 _x15 t h0 _x22
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h3 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 _x15 h2
  have h4 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h2 t _x10 _x9
  have h5 : ¬ p 1 7 := fun t => c312 h _x3 _x2 _x15 _x10 t _x22
  have h6 : ¬ p 0 7 := fun t => c310 h t _x2 _x15 _x10 _x9 _x22
  exact c1507 h h6 h3 h4 h1 _x11 h5
theorem c5484 (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5478 h t _x22 _x9 _x26 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c5482 h t _x22 _x9 _x26 _x3 _x2)
  have h3 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h2 h1 t _x9
  have h4 : ¬ p 1 4 := fun t => c5483 h t h3 h0 _x22 _x9 _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c5473 h t _x22 _x9 _x26 _x3 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h7 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h8 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h9 : p 0 7 := Classical.byContradiction (fun t => c1509 h t _x6 _x26 h3 h4 h5)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1479 h _x6 h8 h5 t h3 _x26)
  have h11 : ¬ p 1 6 := fun t => c634 h h9 _x2 h6 t _x9 _x22
  have h12 : ¬ p 3 4 := fun t => c314 h h9 _x2 h0 t _x9 h10
  have h13 : ¬ p 3 6 := fun t => c638 h h9 _x2 h6 t _x9 h10
  exact c1155 h h7 h8 h12 h13 h11 h3
theorem c5485 (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : ¬ p 4 7 := fun t => c5473 h t _x22 _x9 _x26 _x3 _x2
  have h3 : p 2 4 := Classical.byContradiction (fun t => c5478 h t _x22 _x9 _x26 _x3 _x2)
  have h4 : p 2 7 := Classical.byContradiction (fun t => c5482 h t _x22 _x9 _x26 _x3 _x2)
  have h5 : p 0 6 := Classical.byContradiction (fun t => c5484 h t _x22 _x9 _x26 _x3 _x2)
  have h6 : ¬ p 0 1 := fun t => c608 h h5 t _x9 _x22 h4 h0
  have h7 : ¬ p 1 7 := fun t => c648 h h5 _x3 _x9 t h4 h0
  have h8 : ¬ p 4 6 := fun t => c1792 h h5 _x3 _x22 h4 h3 t
  exact c1459 h h1 h6 h7 h2 h8 _x26
theorem c5486 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1723 h h0 h2 _x15 _x18 h1 t)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h4 t _x10 _x9
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1951 h t h0 _x26 h6 _x15 _x18)
  have h8 : p 3 6 := Classical.byContradiction (fun t => c4528 h _x26 _x18 h5 h6 t _x10 _x9 h1 _x15 h0 _x3)
  exact c1834 h h7 _x2 h4 h8 h3 h5
theorem c5487 (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 1 2 := fun t => c5433 h _x18 _x11 t _x15 _x22 _x3 _x2
  have h4 : ¬ p 3 6 := fun t => c4549 h _x11 _x18 t h2 _x10 h0 _x22 _x15 h1 _x2
  exact c2371 h _x11 h3 _x18 _x22 h4 _x26
theorem c5488 (_x18 : ¬ p 2 7) (_x25 : p 4 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1723 h h2 h4 _x15 _x18 h0 t)
  have h6 : ¬ p 1 4 := fun t => c5486 h t _x18 _x15 _x9 _x26 _x3 _x2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5487 h t h6 _x18 _x15 h0 _x26 _x3 _x2)
  have h8 : ¬ p 1 6 := fun t => c440 h _x3 _x2 h1 t h7 h5
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2327 h h8 h6 _x15 _x18 h0 t)
  have h10 : p 1 2 := Classical.byContradiction (fun t => c767 h h2 h4 _x15 t h8 _x26)
  have h11 : ¬ p 0 7 := fun t => c1834 h t _x2 h1 h9 h5 h3
  have h12 : ¬ p 4 6 := fun t => c2508 h h7 _x9 h9 t _x25 h3
  have h13 : ¬ p 1 7 := fun t => c540 h _x3 _x2 h10 t h3 h5
  exact c1495 h h11 h2 _x26 h12 h6 h13
theorem c5489 (_x13 : p 1 7) (_x8 : p 1 2) (_x6 : ¬ p 0 6) (_x10 : ¬ p 1 4) (_x18 : p 2 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 2 5 := fun t => c556 h _x3 _x2 t h2 _x13 _x9
  have h5 : ¬ p 3 5 := fun t => c540 h _x3 _x2 _x8 _x13 h2 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c787 h _x6 h1 h4 _x15 _x10 t)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1721 h t h3 _x15 h4 h5 _x22)
  exact c646 h h7 _x3 _x9 h6 h0 _x18
theorem c5490 (_x6 : ¬ p 0 6) (_x25 : p 4 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5488 h t _x25 _x15 _x9 _x26 _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h1 h0 t _x9
  have h3 : ¬ p 1 4 := fun t => c324 h _x3 _x2 h1 _x25 t _x9
  have h4 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 1 2 := Classical.byContradiction (fun t => c765 h _x6 h7 _x15 t h2 _x26)
  have h9 : ¬ p 1 7 := fun t => c5489 h t h8 _x6 h3 h1 _x15 h4 _x9 _x3 _x2
  have h10 : p 3 6 := Classical.byContradiction (fun t => c1415 h _x6 h6 h2 h9 h4 t)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1267 h h6 h7 h3 h9 h4 t)
  have h12 : ¬ p 4 6 := fun t => c2304 h _x9 h8 h1 _x25 t h10
  have h13 : ¬ p 0 7 := fun t => c1834 h t _x2 h5 h10 h11 h0
  exact c1477 h h13 h7 h12 _x26 h2 h9
theorem c5491 (_x25 : p 4 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5488 h t _x25 _x15 _x9 _x26 _x3 _x2)
  have h6 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h5 h3 t _x9
  have h7 : p 0 6 := Classical.byContradiction (fun t => c5490 h t _x25 _x15 _x9 _x26 _x3 _x2)
  have h8 : ¬ p 3 4 := fun t => c1784 h h7 _x3 t _x25 h5 h1
  have h9 : ¬ p 1 7 := fun t => c648 h h7 _x3 _x9 t h5 h1
  exact c1275 h h2 h4 h8 h0 h9 h6
theorem c5492 (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h3 : ¬ p 4 7 := fun t => c5491 h t _x15 _x9 _x26 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2009 h h0 h1 h3 h2 t _x26)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h6 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1723 h h0 h1 _x15 _x18 h2 t)
  have h8 : ¬ p 1 4 := fun t => c5486 h t _x18 _x15 _x9 _x26 _x3 _x2
  have h9 : p 1 5 := Classical.byContradiction (fun t => c4549 h t _x18 h4 h6 h8 h5 h2 _x15 h0 _x2)
  have h10 : ¬ p 0 7 := fun t => c1834 h t _x2 h5 h4 h7 h6
  have h11 : ¬ p 1 6 := fun t => c440 h _x3 _x2 h5 t h9 h7
  exact c1493 h h10 h0 _x26 h11 h8 h3
theorem c5493 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x15 : ¬ p 2 4) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c2007 h _x6 h1 _x25 _x22 t _x26)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c765 h _x6 h1 _x15 t _x11 _x26)
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1479 h _x6 h1 _x25 t _x11 _x26)
  exact c540 h _x3 _x2 h3 h4 h0 h2
theorem c5494 (_x15 : ¬ p 2 4) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c5491 h t _x15 _x9 _x26 _x3 _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5492 h t _x15 _x9 _x26 _x3 _x2)
  have h7 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h6 h3 t _x9
  have h8 : p 0 6 := Classical.byContradiction (fun t => c5493 h t h7 h5 _x15 h0 _x26 _x3 _x2)
  have h9 : ¬ p 3 5 := fun t => c1856 h h8 _x3 t h3 h6 h1
  have h10 : ¬ p 1 7 := fun t => c648 h h8 _x3 _x9 t h6 h1
  have h11 : p 4 6 := Classical.byContradiction (fun t => c5314 h h7 t _x15 h8 h1 _x9 h10 _x26 h0 _x3 _x2)
  have h12 : p 1 4 := Classical.byContradiction (fun t => c1267 h h2 h4 t h10 h0 h9)
  exact c204 h _x3 _x2 h1 h11 h12 _x9
theorem c5495 (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5494 h t _x9 _x26 _x3 _x2)
  have h1 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 7 := fun t => c316 h _x3 _x2 h0 _x25 t _x9
  have h7 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h0 _x25 h4 t
  have h8 : p 1 4 := Classical.byContradiction (fun t => c1267 h h3 h5 t h6 h1 h7)
  have h9 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 h8 h0 h2
  have h10 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h2 t h8 _x9
  have h11 : p 0 1 := Classical.byContradiction (fun t => c1385 h h9 t h6 h1 h7 _x26)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c1419 h h9 h3 h7 h1 h6 t)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c2005 h t h5 h10 _x26 h7 h1)
  exact c922 h h13 h11 h12 h2 h0 _x25
theorem c5496 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h3 : ¬ p 4 7 := fun t => c5495 h t _x9 _x26 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2009 h h0 h1 h3 h2 t _x26)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5494 h t _x9 _x26 _x3 _x2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h7 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h8 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h5 h6
  have h9 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h5 _x10 t h4
  have h10 : p 2 5 := Classical.byContradiction (fun t => c1935 h h8 h1 h3 _x18 t _x26)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c1481 h h0 h1 h3 t h9 _x26)
  exact c556 h _x3 _x2 h10 h7 h11 _x9
theorem c5497 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5496 h t _x18 _x9 _x26 _x3 _x2
  have h1 : ¬ p 4 7 := fun t => c5495 h t _x9 _x26 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5494 h t _x9 _x26 _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c899 h h4 h6 h1 _x18 t _x11)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c5113 h _x18 _x11 t h2 h0 h4 h3 _x9 h6 _x2)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5480 h t h7 _x11 h0 _x18 h1 _x9 _x26 h5 h6 _x3)
  have h10 : ¬ p 4 6 := fun t => c206 h h9 _x3 _x9 h7 h2 t
  have h11 : ¬ p 1 7 := fun t => c556 h _x3 _x2 h8 h5 t _x9
  have h12 : ¬ p 0 7 := fun t => c566 h t _x3 _x9 h7 h8 h5
  exact c1495 h h12 h4 _x26 h10 h0 h11
theorem c5498 (_x18 : ¬ p 2 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h3 : ¬ p 4 7 := fun t => c5495 h t _x9 _x26 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2009 h h0 h1 h3 h2 t _x26)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5494 h t _x9 _x26 _x3 _x2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h7 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h8 : ¬ p 1 4 := fun t => c5496 h t _x18 _x9 _x26 _x3 _x2
  have h9 : p 1 5 := Classical.byContradiction (fun t => c5497 h t _x18 _x9 _x26 _x3 _x2)
  have h10 : ¬ p 0 7 := fun t => c4589 h t h9 _x26 h3 h4 h7 h8 h6 h2 _x3 _x2
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1493 h h10 h0 _x26 t h8 h3)
  have h12 : ¬ p 4 6 := fun t => c196 h _x3 _x2 h5 t h11 _x9
  have h13 : ¬ p 3 5 := fun t => c440 h _x3 _x2 h6 h11 h9 t
  exact c2005 h h10 h1 h12 _x26 h13 h2
theorem c5499 (_x6 : ¬ p 0 6) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 4 7 := fun t => c5495 h t _x9 _x26 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c2009 h h1 h2 h3 h0 t _x26)
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5494 h t _x9 _x26 _x3 _x2)
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5498 h t _x9 _x26 _x3 _x2)
  have h7 : ¬ p 1 4 := fun t => c5438 h t h5 h6 h4 _x9 h0 _x3 _x2
  have h8 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h9 : ¬ p 1 5 := fun t => c564 h _x3 _x2 h6 h8 t _x9
  have h10 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c2007 h _x6 h2 h3 h0 t _x26)
  have h12 : p 4 6 := Classical.byContradiction (fun t => c4454 h _x6 h3 h4 h9 _x9 t _x26 h10 h7 h1 _x2)
  exact c2602 h h6 h5 h12 h4 h11 h8
theorem c5500 (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 7 := fun t => c5485 h t _x9 _x26 _x3 _x2
  have h5 : p 2 4 := Classical.byContradiction (fun t => c5494 h t _x9 _x26 _x3 _x2)
  have h6 : ¬ p 4 7 := fun t => c5495 h t _x9 _x26 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2009 h h1 h3 h6 h4 t _x26)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5498 h t _x9 _x26 _x3 _x2)
  have h9 : ¬ p 1 4 := fun t => c5438 h t h5 h8 h7 _x9 h4 _x3 _x2
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5499 h t _x9 _x26 _x3 _x2)
  have h11 : ¬ p 3 5 := fun t => c1856 h h10 _x3 t h2 h8 h0
  have h12 : ¬ p 1 7 := fun t => c648 h h10 _x3 _x9 t h8 h0
  exact c1267 h h1 h3 h9 h12 h4 h11
theorem c5501 (_x7 : p 0 7) (_x21 : p 3 6) (_x24 : ¬ p 4 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 5 := fun t => c1834 h _x7 _x2 h0 _x21 t h2
  have h5 : p 1 2 := Classical.byContradiction (fun t => c113 h h1 h3 _x15 t _x9 h4)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c1161 h h1 h3 _x24 t _x9 h4)
  exact c626 h _x7 _x2 h5 h6 _x21 _x22
theorem c5502 (_x25 : p 4 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 h1 t _x25 _x22
  have h6 : ¬ p 1 4 := fun t => c5415 h _x15 t _x25 h0 _x22 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h4 h6 h0 t _x26)
  have h8 : ¬ p 0 7 := fun t => c5501 h t h7 h5 _x22 _x15 h0 _x3 _x2
  have h9 : p 1 7 := Classical.byContradiction (fun t => c1495 h h8 h2 _x26 h5 h6 t)
  have h10 : ¬ p 1 6 := fun t => c636 h _x3 _x2 h1 t h9 _x22
  have h11 : p 1 2 := Classical.byContradiction (fun t => c767 h h2 h4 _x15 t h10 _x26)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1161 h h2 h4 h5 h10 h0 t)
  exact c540 h _x3 _x2 h11 h9 h3 h12
theorem c5503 (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x10 : p 1 4) (_x25 : ¬ p 4 7) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : p 2 3 := Classical.byContradiction (fun t => c115 h h1 h3 _x15 t _x9 _x11)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c899 h h1 h3 _x25 _x18 t _x11)
  have h6 : p 1 7 := Classical.byContradiction (fun t => c891 h h1 h3 _x15 _x18 t _x11)
  have h7 : ¬ p 4 5 := fun t => c2172 h _x10 h5 h4 _x22 h2 t
  have h8 : ¬ p 0 6 := fun t => c658 h t _x3 _x22 h6 h5 h0
  have h9 : ¬ p 3 5 := fun t => c540 h _x3 _x2 h5 h6 h2 t
  have h10 : ¬ p 1 6 := fun t => c636 h _x3 _x2 h0 t h6 _x22
  exact c1159 h h8 h3 h7 h9 _x9 h10
theorem c5504 (_x11 : p 1 5) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 2 := fun t => c536 h _x3 _x2 t _x11 h3 _x22
  have h6 : p 1 6 := Classical.byContradiction (fun t => c767 h h2 h4 _x15 h5 t _x26)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c113 h h2 h4 _x15 h5 h0 t)
  exact c440 h _x3 _x2 h1 h6 _x11 h7
theorem c5505 (_x6 : ¬ p 0 6) (_x18 : p 2 7) (_x10 : p 1 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1149 h _x6 h1 t h0 _x11 _x26)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c1479 h _x6 h1 _x25 t _x11 _x26)
  exact c320 h _x3 _x2 _x18 h3 _x10 h2
theorem c5506 (_x10 : p 1 4) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h3 : ¬ p 1 5 := fun t => c5504 h t _x22 _x15 _x26 _x3 _x2
  have h4 : p 2 3 := Classical.byContradiction (fun t => c115 h h0 h1 _x15 t h2 h3)
  have h5 : ¬ p 4 7 := fun t => c5502 h t _x22 _x15 _x26 _x3 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h7 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5503 h h3 t _x10 h5 _x22 _x15 h2 _x3 _x2)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c5505 h t h8 _x10 h3 h5 _x26 _x3 _x2)
  have h10 : ¬ p 2 5 := fun t => c1868 h h9 _x3 _x22 h7 t h6
  have h11 : ¬ p 3 5 := fun t => c1856 h h9 _x3 t h7 h8 h6
  have h12 : p 0 1 := Classical.byContradiction (fun t => c21 h h1 t h2 h11 h10 _x15)
  have h13 : p 1 7 := Classical.byContradiction (fun t => c1281 h h0 h1 h5 t h2 h11)
  exact c622 h h9 h12 h13 _x22 h4 h6
theorem c5507 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x10 : ¬ p 1 4) (_x11 : ¬ p 1 5) (_x25 : ¬ p 4 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 7 := fun t => c4451 h t _x25 _x21 _x9 _x18 h2 h0 _x10 _x3 _x2
  exact c903 h h3 h1 _x11 _x10 _x15 _x18
theorem c5508 (_x6 : ¬ p 0 6) (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5506 h t _x22 _x15 _x26 _x3 _x2
  have h1 : ¬ p 1 5 := fun t => c5504 h t _x22 _x15 _x26 _x3 _x2
  have h2 : ¬ p 4 7 := fun t => c5502 h t _x22 _x15 _x26 _x3 _x2
  have h3 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 1 2 := fun t => c5425 h _x6 h1 t h0 _x26 h2 h3 _x3 _x2
  exact c765 h _x6 h4 _x15 h5 h1 _x26
theorem c5509 (_x22 : p 3 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c5502 h t _x22 _x15 _x26 _x3 _x2
  have h6 : ¬ p 1 5 := fun t => c5504 h t _x22 _x15 _x26 _x3 _x2
  have h7 : p 2 3 := Classical.byContradiction (fun t => c115 h h2 h4 _x15 t h0 h6)
  have h8 : ¬ p 1 4 := fun t => c5506 h t _x22 _x15 _x26 _x3 _x2
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h4 h8 h0 t _x26)
  have h10 : p 2 7 := Classical.byContradiction (fun t => c5507 h t h9 h8 h6 h5 _x15 h0 _x3 _x2)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c5508 h t _x22 _x15 _x26 _x3 _x2)
  have h12 : ¬ p 2 5 := fun t => c1868 h h11 _x3 _x22 h3 t h1
  have h13 : ¬ p 3 5 := fun t => c1856 h h11 _x3 t h3 h10 h1
  have h14 : p 0 1 := Classical.byContradiction (fun t => c21 h h4 t h0 h13 h12 _x15)
  have h15 : p 1 7 := Classical.byContradiction (fun t => c1281 h h2 h4 h5 t h0 h13)
  exact c622 h h11 h14 h15 _x22 h7 h1
theorem c5510 (_x6 : ¬ p 0 6) (_x14 : p 2 3) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 _x9 _x22)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c765 h _x6 _x4 _x15 t _x11 _x26)
  exact c334 h h0 _x3 _x14 h1 _x10 _x25
theorem c5511 (_x6 : p 0 6) (_x18 : p 2 7) (_x10 : p 1 4) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 3 4 := fun t => c1784 h _x6 _x3 t _x25 _x18 h1
  have h5 : ¬ p 1 6 := fun t => c956 h _x6 _x2 _x18 _x25 _x10 t
  exact c1151 h h2 h3 h4 h0 h5 _x26
theorem c5512 (_x11 : ¬ p 1 5) (_x6 : ¬ p 0 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x26 : ¬ p 5 6) (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x3 : p 0 3) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c115 h _x5 _x4 _x15 t _x9 _x11)
  exact c5510 h _x6 h0 _x11 _x10 _x25 _x22 _x15 _x9 _x26 _x4 _x3
theorem c5513 (_x10 : p 1 4) (_x25 : p 4 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5509 h t _x15 _x26 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5440 h t _x10 _x15 _x25 h1 h0 h3 h4 h5 _x3)
  have h7 : ¬ p 0 6 := fun t => c5511 h t h6 _x10 _x25 _x26 _x3 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c5512 h t h7 _x10 _x25 h0 _x15 h1 _x26 h3 h5 _x3)
  have h9 : ¬ p 3 5 := fun t => c5443 h t h8 h6 _x10 _x15 _x25 h0 _x3 _x2
  have h10 : ¬ p 4 6 := fun t => c2460 h h8 _x10 t h2 h6 h4
  have h11 : p 1 2 := Classical.byContradiction (fun t => c113 h h3 h5 _x15 t h1 h9)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1597 h h7 h5 _x15 t h9 _x26)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c2005 h t h5 h10 _x26 h9 h0)
  exact c574 h h13 _x3 h12 h11 h8 h4
theorem c5514 (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h1 _x10 h0 t _x26)
  have h4 : ¬ p 3 7 := fun t => c5509 h t _x15 _x26 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1723 h h2 h1 _x15 _x18 h4 t)
  have h7 : p 0 1 := Classical.byContradiction (fun t => c261 h h1 t h0 h4 _x18 _x15)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c5487 h t _x10 _x18 _x15 h4 _x26 _x3 _x2)
  exact c392 h _x2 h7 h8 h6 h3 h5
theorem c5515 (_x6 : ¬ p 0 6) (_x24 : ¬ p 4 6) (_x10 : ¬ p 1 4) (_x22 : ¬ p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h1 _x10 h0 t _x26)
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h1 _x10 h0 t _x26)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1365 h t _x6 _x24 _x10 h0 _x22)
  exact c1834 h h7 _x2 h4 h3 h6 h5
theorem c5516 (_x25 : p 4 7) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5509 h t _x15 _x26 _x3 _x2
  have h1 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h3 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 1 4 := fun t => c5513 h t _x25 _x15 _x26 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1143 h h3 h5 h6 h1 t _x26)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5514 h t h6 _x15 _x26 _x3 _x2)
  have h9 : ¬ p 4 6 := fun t => c1776 h _x3 _x2 h8 _x25 t h7
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5515 h t h9 h6 h0 _x26 _x3 _x2)
  have h11 : ¬ p 3 4 := fun t => c1784 h h10 _x3 t _x25 h8 h2
  have h12 : ¬ p 3 5 := fun t => c1856 h h10 _x3 t h4 h8 h2
  have h13 : p 1 6 := Classical.byContradiction (fun t => c1151 h h3 h5 h11 h1 t _x26)
  have h14 : p 0 1 := Classical.byContradiction (fun t => c1059 h h3 t h1 h11 h9 _x26)
  have h15 : p 1 2 := Classical.byContradiction (fun t => c113 h h3 h5 _x15 t h1 h12)
  have h16 : ¬ p 0 7 := fun t => c654 h t _x3 h7 h13 h15 h8
  have h17 : ¬ p 1 5 := fun t => c992 h h10 h14 t h4 h8 h2
  exact c1287 h h16 h3 h17 h6 h11 h0
theorem c5517 (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x21 : p 3 6) (_x22 : ¬ p 3 7) (_x15 : ¬ p 2 4) (_x9 : ¬ p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1723 h h1 h2 _x15 _x18 _x22 t)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c261 h h2 t _x9 _x22 _x18 _x15)
  exact c392 h _x2 h4 _x11 h3 _x21 h0
theorem c5518 (_x6 : ¬ p 0 6) (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5509 h t _x15 _x26 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c5516 h t _x15 _x26 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1283 h h2 h3 h4 h1 h0 t)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c2007 h _x6 h3 h4 h1 t _x26)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1355 h _x6 h3 h4 h1 h0 t)
  exact c440 h _x3 _x2 h6 h8 h5 h7
theorem c5519 (_x15 : ¬ p 2 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5509 h t _x15 _x26 _x3 _x2
  have h6 : ¬ p 4 7 := fun t => c5516 h t _x15 _x26 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2009 h h2 h4 h6 h5 t _x26)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1283 h h2 h4 h6 h5 h0 t)
  have h9 : p 2 7 := Classical.byContradiction (fun t => c5517 h t h8 h7 h5 _x15 h0 _x3 _x2)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5518 h t _x15 _x26 _x3 _x2)
  have h11 : ¬ p 3 5 := fun t => c1856 h h10 _x3 t h3 h9 h1
  have h12 : ¬ p 0 1 := fun t => c992 h h10 t h8 h3 h9 h1
  have h13 : ¬ p 1 6 := fun t => c1028 h h10 _x2 h9 h3 h8 t
  have h14 : p 1 2 := Classical.byContradiction (fun t => c113 h h2 h4 _x15 t h0 h11)
  have h15 : p 0 7 := Classical.byContradiction (fun t => c1381 h t h12 h13 _x26 h11 h5)
  exact c1050 h h15 h10 h1 h14 h8 h3
theorem c5520 (_x25 : p 4 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h2 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h1 t h0 _x22
  have h3 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : ¬ p 4 6 := fun t => c1768 h _x3 _x2 h4 t _x25 _x22
  have h7 : ¬ p 0 6 := fun t => c1796 h t _x3 _x22 _x25 h1 h4
  have h8 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h1 _x25 h0 t
  have h9 : p 0 1 := Classical.byContradiction (fun t => c1061 h h7 t h3 h8 h2 h6)
  have h10 : p 1 4 := Classical.byContradiction (fun t => c1141 h h7 h5 t h3 h8 _x26)
  have h11 : ¬ p 2 5 := fun t => c816 h _x2 h9 h10 _x25 h0 t
  have h12 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h1 h10 t _x22
  have h13 : ¬ p 2 7 := fun t => c268 h _x3 h9 h10 h1 t _x22
  have h14 : ¬ p 3 6 := fun t => c148 h _x3 h9 h10 h1 h4 t
  exact c2389 h h12 h3 h14 _x26 h11 h13
theorem c5521 (_x10 : p 1 4) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 4 7 := fun t => c5520 h t _x22 _x26 _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h3 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h2 t h1 _x22
  have h4 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 1 7 := fun t => c312 h _x3 _x2 h2 _x10 t _x22
  have h8 : p 1 6 := Classical.byContradiction (fun t => c1481 h h5 h6 h0 h7 t _x26)
  have h9 : p 3 6 := Classical.byContradiction (fun t => c2509 h h7 h4 t _x26 h3 h0)
  exact c192 h _x3 _x2 h2 _x10 h8 h9
theorem c5522 (_x18 : ¬ p 2 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 1 4 := fun t => c5521 h t _x22 _x26 _x3 _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h1 h3 h0 t _x26)
  have h5 : ¬ p 4 7 := fun t => c5520 h t _x22 _x26 _x3 _x2
  have h6 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h8 : ¬ p 4 5 := fun t => c1652 h _x3 _x2 h7 t h6 _x22
  have h9 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h10 : ¬ p 0 7 := fun t => c4451 h t h5 h4 h0 _x18 h6 h9 h3 _x3 _x2
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1493 h h10 h2 _x26 t h3 h5)
  have h12 : p 1 2 := Classical.byContradiction (fun t => c909 h h10 h2 h8 h3 t _x18)
  have h13 : ¬ p 1 7 := fun t => c636 h _x3 _x2 h9 h11 t _x22
  have h14 : ¬ p 2 5 := fun t => c2360 h h11 h12 t h6 _x22 h4
  exact c883 h h2 h1 h3 h13 _x18 h14
theorem c5523 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5522 h t _x22 _x26 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h2 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h3 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h4 : ¬ p 1 4 := fun t => c5521 h t _x22 _x26 _x3 _x2
  have h5 : p 3 6 := Classical.byContradiction (fun t => c1143 h h3 h2 h4 h1 t _x26)
  have h6 : ¬ p 4 7 := fun t => c5520 h t _x22 _x26 _x3 _x2
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h9 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c4458 h _x6 _x11 h6 h5 h1 t _x26 h9 h8 h4 h3 _x2)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1141 h _x6 h2 h4 h1 t _x26)
  exact c2602 h h0 h7 h10 h5 h11 h9
theorem c5524 (_x6 : p 0 6) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5522 h t _x22 _x26 _x3 _x2)
  have h1 : ¬ p 4 7 := fun t => c5520 h t _x22 _x26 _x3 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h3 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : ¬ p 3 5 := fun t => c1856 h _x6 _x3 t h6 h0 h4
  have h9 : ¬ p 4 6 := fun t => c1792 h _x6 _x3 _x22 h0 h2 t
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1281 h h5 h7 h1 t h3 h8)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1161 h h5 h7 h9 t h3 h8)
  exact c636 h _x3 _x2 h4 h11 h10 _x22
theorem c5525 (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h1 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h5 : ¬ p 4 7 := fun t => c5520 h t _x22 _x26 _x3 _x2
  have h6 : ¬ p 1 4 := fun t => c5521 h t _x22 _x26 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c1143 h h2 h4 h6 h1 t _x26)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5522 h t _x22 _x26 _x3 _x2)
  have h9 : ¬ p 0 6 := fun t => c5524 h t _x22 _x26 _x3 _x2
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1141 h h9 h4 h6 h1 t _x26)
  have h11 : p 1 5 := Classical.byContradiction (fun t => c5523 h h9 t _x22 _x26 _x3 _x2)
  have h12 : ¬ p 4 6 := fun t => c2602 h h8 h0 t h7 h10 h3
  have h13 : ¬ p 0 1 := fun t => c512 h _x2 t h11 h10 _x22 h8
  have h14 : ¬ p 1 7 := fun t => c560 h _x3 _x2 h8 t h11 h10
  exact c1459 h h2 h13 h14 h5 h12 _x26
theorem c5526 (_x6 : ¬ p 0 6) (_x11 : ¬ p 1 5) (_x18 : ¬ p 2 7) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1437 h t _x6 _x26 _x11 h2 h0)
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1149 h _x6 h6 t h2 _x11 _x26)
  have h9 : ¬ p 3 6 := fun t => c1786 h h7 _x3 t h3 h1 _x25
  have h10 : ¬ p 2 5 := fun t => c1668 h _x3 _x2 t h5 _x25 h8
  exact c1871 h _x6 h4 h10 _x18 h0 h9
theorem c5527 (_x21 : p 3 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : ¬ p 0 7 := fun t => c1786 h t _x3 _x21 h3 h1 _x25
  have h6 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h1 _x10 t _x21
  exact c1421 h h5 h4 _x26 h6 h2 h0
theorem c5528 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c5527 h t _x10 _x25 _x26 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h2 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c5526 h t _x11 _x18 _x25 _x26 _x3 _x2)
  have h7 : p 1 2 := Classical.byContradiction (fun t => c2371 h _x11 t _x18 h1 h0 _x26)
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1163 h h4 h5 t h0 h2 _x11)
  have h9 : ¬ p 0 7 := fun t => c978 h t h6 h3 h7 _x10 _x25
  have h10 : ¬ p 1 7 := fun t => c940 h h6 _x2 h7 t _x25 h8
  exact c1423 h h9 h4 _x26 h0 h2 h10
theorem c5529 (_x10 : p 1 4) (_x18 : ¬ p 2 7) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c5528 h t _x10 _x18 _x25 _x26 _x3 _x2)
  have h7 : ¬ p 1 6 := fun t => c2484 h t h6 h5 _x25 h1 h3
  have h8 : ¬ p 0 7 := fun t => c854 h t _x2 h1 _x10 h6 h5
  exact c1421 h h8 h4 _x26 h7 h2 h0
theorem c5530 (_x10 : ¬ p 1 4) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 3 5 := fun t => c1656 h _x3 _x2 h0 _x25 h1 t
  have h3 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h6 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h7 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h8 : p 3 6 := Classical.byContradiction (fun t => c1143 h h6 h7 _x10 h4 t _x26)
  have h9 : p 0 6 := Classical.byContradiction (fun t => c1141 h t h7 _x10 h4 h2 _x26)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1267 h h6 h7 _x10 t h3 h2)
  have h11 : ¬ p 0 7 := fun t => c1786 h t _x3 h8 h5 h0 _x25
  have h12 : ¬ p 1 6 := fun t => c944 h h9 _x2 h0 _x25 h10 t
  exact c1421 h h11 h6 _x26 h12 h4 h3
theorem c5531 (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h2 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h4 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h5 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h6 : p 1 4 := Classical.byContradiction (fun t => c5530 h t _x25 _x26 _x3 _x2)
  have h7 : ¬ p 3 6 := fun t => c5527 h t h6 _x25 _x26 _x3 _x2
  have h8 : p 2 7 := Classical.byContradiction (fun t => c5529 h h6 t _x25 _x26 _x3 _x2)
  have h9 : ¬ p 1 5 := fun t => c5453 h h6 t _x2 h8 h1 h2 _x26 h0 _x3
  have h10 : ¬ p 0 6 := fun t => c5511 h t h8 h6 _x25 _x26 _x3 _x2
  have h11 : p 4 6 := Classical.byContradiction (fun t => c1163 h h4 h5 t h7 h2 h9)
  have h12 : p 1 7 := Classical.byContradiction (fun t => c1415 h h10 h4 h9 t h0 h7)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1437 h t h10 _x26 h9 h2 h0)
  exact c950 h h13 _x2 h3 h11 h6 h12
theorem c5532 (_x10 : p 1 4) (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h1 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 4 7 := fun t => c5531 h t _x26 _x3 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1283 h h2 h3 h4 h1 h0 t)
  have h6 : p 3 6 := Classical.byContradiction (fun t => c2009 h h2 h3 h4 h1 t _x26)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c5519 h t _x26 _x3 _x2)
  have h8 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h9 : ¬ p 1 6 := fun t => c192 h _x3 _x2 h7 _x10 t h6
  have h10 : ¬ p 0 7 := fun t => c854 h t _x2 h7 _x10 h5 h8
  exact c1421 h h10 h2 _x26 h9 h0 h1
theorem c5534 (_x26 : ¬ p 5 6) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h1 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h2 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h3 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h4 : ¬ p 1 3 := fun t => c5500 h t _x26 _x3 _x2
  have h5 : ¬ p 3 7 := fun t => c5525 h t _x26 _x3 _x2
  have h6 : ¬ p 4 7 := fun t => c5531 h t _x26 _x3 _x2
  have h7 : p 3 6 := Classical.byContradiction (fun t => c2009 h h1 h3 h6 h5 t _x26)
  have h8 : p 1 5 := Classical.byContradiction (fun t => c1283 h h1 h3 h6 h5 h4 t)
  have h9 : ¬ p 1 4 := fun t => c5532 h t _x26 _x3 _x2
  have h10 : ¬ p 0 7 := fun t => c4589 h t h8 _x26 h6 h7 h2 h9 h0 h5 _x3 _x2
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1421 h h10 h1 _x26 t h4 h5)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1289 h h10 h1 t h4 h9 h6)
  exact c440 h _x3 _x2 h0 h11 h8 h12
theorem c5535 (_x18 : ¬ p 2 7) (_x15 : ¬ p 2 4) (_x11 : ¬ p 1 5) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5534 h t _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 h1 h2 h0 t
  have h4 : ¬ p 4 7 := fun t => c3393 h t h2 h0
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c899 h h5 h6 h4 _x18 t _x11)
  exact c5433 h _x18 _x11 h7 _x15 h3 _x3 _x2
theorem c5536 (_x7 : p 0 7) (_x10 : p 1 4) (_x21 : ¬ p 3 6) (_x11 : ¬ p 1 5) (_x9 : p 1 3) (_x22 : ¬ p 3 7) (_x26 : p 5 6) (_x27 : p 5 7) (_x3 : p 0 3) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 6 := fun t => c1394 h _x7 _x3 _x9 t _x26 _x27
  have h2 : ¬ p 4 5 := fun t => c1226 h _x7 _x3 _x9 _x10 t _x27
  exact c2547 h h1 _x11 h2 h0 _x22 _x21
theorem c5537 (_x10 : p 1 4) (_x18 : p 2 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5534 h t _x3 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 3 6 := fun t => c1848 h _x3 _x2 _x18 h1 h0 t
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h4 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h3 h0 t _x9
  have h5 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 h3 h0 h1 t
  have h6 : ¬ p 4 7 := fun t => c3393 h t h0 h1
  have h7 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h8 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h3 t _x10 _x9
  have h9 : ¬ p 0 7 := fun t => c5536 h t _x10 h2 h4 _x9 h5 h0 h1 _x3
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2017 h h9 h7 t h8 h2 h5)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1485 h h9 h7 h4 t h8 h6)
  exact c2456 h h11 _x10 h10 h1 _x18 h3
theorem c5538 (_x18 : p 2 7) (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5534 h t _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h1 h0 t _x9
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h4 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 h1 h0 h3 t
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 3 6 := fun t => c1848 h _x3 _x2 _x18 h3 h0 t
  have h8 : ¬ p 1 4 := fun t => c5537 h t _x18 _x9 _x3 _x2
  have h9 : p 0 6 := Classical.byContradiction (fun t => c2907 h h6 h4 h1 _x9 h7 h2 h8 _x18 t h0)
  have h10 : ¬ p 1 7 := fun t => c1396 h h9 _x3 _x9 t h3 h0
  have h11 : ¬ p 3 5 := fun t => c1856 h h9 _x3 t h3 _x18 h1
  exact c1267 h h5 h6 h8 h10 h4 h11
theorem c5539 (_x10 : p 1 4) (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 6 := Classical.byContradiction (fun t => c5534 h t _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h1 h0 t _x9
  have h3 : ¬ p 2 7 := fun t => c5538 h t _x9 _x3 _x2
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5535 h h3 t h2 _x3 _x2)
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h6 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 h1 h0 h5 t
  have h7 : ¬ p 4 7 := fun t => c3393 h t h0 h5
  have h8 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h9 : ¬ p 0 6 := fun t => c210 h t _x3 _x9 _x10 h4 h1
  have h10 : ¬ p 3 5 := fun t => c2116 h _x10 _x9 t h0 h1 h4
  have h11 : ¬ p 4 6 := fun t => c204 h _x3 _x2 h1 t _x10 _x9
  exact c2015 h h9 h8 h10 h6 h7 h11
theorem c5540 (_x9 : p 1 3) (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h2 : p 5 6 := Classical.byContradiction (fun t => c5534 h t _x3 _x2)
  have h3 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 h1 h2 h0 t
  have h4 : ¬ p 4 7 := fun t => c3393 h t h2 h0
  have h5 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h6 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h7 : ¬ p 1 5 := fun t => c444 h _x3 _x2 h1 h2 t _x9
  have h8 : ¬ p 2 7 := fun t => c5538 h t _x9 _x3 _x2
  have h9 : p 1 2 := Classical.byContradiction (fun t => c899 h h5 h6 h4 h8 t h7)
  have h10 : p 2 4 := Classical.byContradiction (fun t => c5535 h h8 t h7 _x3 _x2)
  have h11 : ¬ p 1 4 := fun t => c5539 h t _x9 _x3 _x2
  have h12 : p 2 5 := Classical.byContradiction (fun t => c5113 h h8 h7 t h10 h11 h5 h3 _x9 h6 _x2)
  have h13 : ¬ p 1 6 := fun t => c436 h _x3 _x2 h12 h2 t _x9
  have h14 : ¬ p 1 7 := fun t => c556 h _x3 _x2 h12 h0 t _x9
  have h15 : ¬ p 0 6 := fun t => c446 h t _x3 _x9 h9 h12 h2
  have h16 : p 4 5 := Classical.byContradiction (fun t => c1491 h h15 h5 t h4 h14 h13)
  have h17 : p 3 6 := Classical.byContradiction (fun t => c1415 h h15 h5 h7 h14 h3 t)
  exact c1532 h _x3 _x2 h10 h16 h2 h17
theorem c5541 (_x3 : p 0 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c4812 h t _x3 _x2
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5213 h t _x3 _x2)
  have h2 : ¬ p 0 5 := fun t => c5395 h t _x3 _x2
  have h3 : p 2 6 := Classical.byContradiction (fun t => c5469 h t _x3 _x2)
  have h4 : p 5 6 := Classical.byContradiction (fun t => c5534 h t _x3 _x2)
  have h5 : ¬ p 4 7 := fun t => c3393 h t h4 h1
  have h6 : ¬ p 3 7 := fun t => c1840 h _x3 _x2 h3 h4 h1 t
  have h7 : ¬ p 1 3 := fun t => c5540 h t _x3 _x2
  have h8 : ¬ p 1 5 := fun t => c3533 h h3 t h7 h4 h1
  exact c1283 h h2 h0 h5 h6 h7 h8
theorem c5542 (_x6 : ¬ p 0 6) (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1855 h _x6 h1 t _x27 h0 _x17)
  have h3 : p 2 5 := Classical.byContradiction (fun t => c4324 h _x11 _x21 t _x17 _x27 _x22 _x26 _x15 _x9 _x10 _x6 _x4 _x2)
  exact c82 h _x4 _x2 h3 h2 _x9 _x10
theorem c5543 (_x21 : p 3 6) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 _x10 _x9 _x22 t
  have h1 : p 0 6 := Classical.byContradiction (fun t => c5542 h t _x21 h0 _x4 _x11 _x10 _x15 _x17 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 1 7 := fun t => c1344 h h1 _x4 _x10 t _x22 _x21
  have h3 : ¬ p 1 6 := fun t => c1356 h h1 _x4 _x25 _x22 _x9 t
  have h4 : ¬ p 4 5 := fun t => c1174 h h1 _x5 t _x10 _x9 _x21
  exact c2485 h h2 h3 _x17 _x15 h4 h0
theorem c5544 (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h2 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 _x10 _x9 _x22 t
  have h3 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h4 : ¬ p 3 6 := fun t => c5543 h t _x4 _x11 _x10 _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h5 : ¬ p 0 7 := fun t => c4327 h t h4 _x11 _x17 _x22 _x26 _x15 _x9 _x10 _x5 _x4 _x2
  have h6 : p 0 6 := Classical.byContradiction (fun t => c1049 h h5 t _x17 h3 _x11 h2)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c653 h h5 h0 h4 t h3 h1)
  exact c1356 h h6 _x4 _x25 _x22 _x9 h7
theorem c5545 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 4 := fun t => c5544 h t _x11 _x10 _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1587 h h1 h0 t _x26 _x17 _x15)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c705 h h1 t _x11 _x26 _x17 _x15)
  exact c1198 h _x5 h3 _x10 _x25 _x22 h2
theorem c5546 (_x21 : p 3 6) (_x14 : ¬ p 2 3) (_x27 : p 5 7) (_x1 : ¬ p 0 1) (_x20 : p 3 5) (_x11 : p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 4 6 := fun t => c2532 h _x11 _x10 t _x21 _x22 _x27
  have h1 : ¬ p 1 6 := fun t => c2540 h t _x10 _x25 _x27 _x20 _x21
  exact c165 h _x3 _x1 h1 h0 _x15 _x14
theorem c5547 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 5 := Classical.byContradiction (fun t => c5545 h t _x10 _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t _x22 _x9 h1
  have h3 : ¬ p 0 4 := fun t => c1284 h _x5 t _x25 _x22 _x9 h1
  have h4 : p 3 5 := Classical.byContradiction (fun t => c1587 h h3 h0 t _x26 _x17 _x15)
  have h5 : ¬ p 0 1 := fun t => c1198 h _x5 t _x10 _x25 _x22 h4
  have h6 : ¬ p 0 7 := fun t => c1290 h t _x5 h4 _x9 _x10 _x25
  have h7 : p 5 7 := Classical.byContradiction (fun t => c1921 h h6 h3 _x15 _x17 _x26 t)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1925 h h6 h3 t _x26 _x17 h2)
  have h9 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h7
  have h10 : ¬ p 2 3 := fun t => c62 h _x5 _x2 t _x9 _x10 h8
  have h11 : ¬ p 3 6 := fun t => c5546 h t h10 h7 h5 h4 h1 _x10 _x15 _x25 _x22 h0
  have h12 : p 1 6 := Classical.byContradiction (fun t => c225 h h3 h0 h11 t h9 _x15)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c123 h h3 h5 h9 h10 h11 t)
  exact c2504 h h12 _x9 h4 h7 _x25 h13
theorem c5548 (_x13 : p 1 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h1 : ¬ p 1 4 := fun t => c5547 h t _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 3 5 := fun t => c1282 h _x5 _x4 _x25 _x13 _x9 t
  have h4 : ¬ p 2 3 := fun t => c304 h _x4 _x2 t _x9 _x13 _x25
  have h5 : p 0 6 := Classical.byContradiction (fun t => c461 h t h2 h3 _x11 h0 _x17)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2125 h t h1 _x15 h4 h3 _x26)
  exact c1356 h h5 _x4 _x25 _x22 _x9 h6
theorem c5550 (_x6 : ¬ p 0 6) (_x27 : p 5 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 3 4 := fun t => c4220 h _x27 _x26 _x15 t _x9 _x22 _x10 _x6 _x5 _x4 _x2
  exact c1117 h _x6 h0 h1 _x10 _x11 _x26
theorem c5551 (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5547 h t _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h2 : ¬ p 1 7 := fun t => c5548 h t _x4 _x11 _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c2449 h h2 h0 _x15 _x17 _x26 t)
  have h4 : p 0 6 := Classical.byContradiction (fun t => c5550 h t h3 _x4 _x11 h0 _x15 _x5 _x22 _x9 _x26 _x2)
  have h5 : ¬ p 1 6 := fun t => c1428 h h4 _x5 h3 _x22 _x9 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c3685 h _x15 _x26 h1 h5 h3 _x11 _x22 t h0 h4 _x4 _x2)
  exact c5242 h _x11 h6 _x17 h4 h2 _x26 h0 _x15 _x5 h3 _x2
theorem c5552 (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x11 : ¬ p 1 5) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 6 := Classical.byContradiction (fun t => c1139 h _x4 h0 t _x26 _x11 _x10)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1587 h _x4 h0 t _x26 _x17 _x15)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h4 : p 0 7 := Classical.byContradiction (fun t => c1921 h t _x4 _x15 _x17 _x26 _x27)
  have h5 : ¬ p 2 7 := fun t => c558 h _x5 _x2 t h3 _x9 h2
  have h6 : ¬ p 4 6 := fun t => c2014 h h4 _x5 h2 h1 t _x25
  exact c2459 h _x11 _x10 h6 _x17 h5 _x27
theorem c5553 (_x11 : ¬ p 1 5) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5547 h t _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 4 := fun t => c5551 h t _x11 _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1587 h h2 h1 t _x26 _x17 _x15)
  have h4 : p 0 1 := Classical.byContradiction (fun t => c705 h h2 t _x11 _x26 _x17 _x15)
  have h5 : ¬ p 4 5 := fun t => c1186 h _x5 h4 _x9 _x22 _x25 t
  have h6 : p 2 3 := Classical.byContradiction (fun t => c1571 h h2 h1 t _x17 _x26 h5)
  have h7 : p 5 7 := Classical.byContradiction (fun t => c5552 h t h2 _x11 h0 _x15 _x17 _x5 _x25 _x9 _x26 _x2)
  have h8 : ¬ p 2 7 := fun t => c500 h _x2 h4 _x9 h3 h7 t
  have h9 : ¬ p 1 7 := fun t => c528 h _x2 h4 t h7 h3 h6
  exact c2453 h h9 h0 h5 _x26 _x17 h8
theorem c5554 (_x27 : ¬ p 5 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x18 : ¬ p 2 7) (_x11 : p 1 5) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x22 : p 3 7) (_x26 : ¬ p 5 6) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1921 h t _x4 _x15 _x17 _x26 _x27)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 _x18 _x27 _x26)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1923 h t _x4 _x15 _x18 _x27 _x26)
  exact c1432 h h0 h2 h1 _x11 _x20 _x22
theorem c5555 (_x6 : ¬ p 0 6) (_x24 : ¬ p 4 6) (_x8 : ¬ p 1 2) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x18 : ¬ p 2 7) (_x10 : ¬ p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 7 := Classical.byContradiction (fun t => c959 h _x6 _x4 _x10 t _x18 _x17)
  have h2 : p 2 3 := Classical.byContradiction (fun t => c213 h _x6 h0 t _x8 _x10 _x24)
  exact c544 h _x5 _x2 h2 _x9 h1 _x27
theorem c5556 (_x15 : ¬ p 2 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 1 4 := fun t => c5547 h t _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h2 : p 1 5 := Classical.byContradiction (fun t => c5553 h t _x15 _x17 _x5 _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t _x22 _x9 h2
  have h4 : ¬ p 0 4 := fun t => c1284 h _x5 t _x25 _x22 _x9 h2
  have h5 : p 3 5 := Classical.byContradiction (fun t => c1587 h h4 h0 t _x26 _x17 _x15)
  have h6 : p 5 7 := Classical.byContradiction (fun t => c5554 h t h5 h4 h3 h2 h1 _x15 _x17 _x22 _x26)
  have h7 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h6
  have h8 : p 3 6 := Classical.byContradiction (fun t => c227 h h4 h0 t _x17 h7 h1)
  have h9 : ¬ p 4 6 := fun t => c2508 h h2 _x9 h8 t _x25 h6
  have h10 : p 0 6 := Classical.byContradiction (fun t => c5555 h t h9 h7 h6 h4 h3 h1 _x17 _x5 _x9 _x2)
  have h11 : ¬ p 1 6 := fun t => c1428 h h10 _x5 h6 _x22 _x9 t
  have h12 : ¬ p 1 7 := fun t => c1416 h h10 _x5 h2 t _x22 h8
  have h13 : ¬ p 0 7 := fun t => c1434 h t h10 h8 _x9 h2 h6
  exact c961 h h13 h4 _x15 _x17 h11 h12
theorem c5557 (_x21 : p 3 6) (_x11 : ¬ p 1 5) (_x18 : p 2 7) (_x10 : p 1 4) (_x4 : ¬ p 0 4) (_x8 : p 1 2) (_x20 : ¬ p 3 5) (_x15 : p 2 4) (_x22 : p 3 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 1 6 := fun t => c2328 h t _x10 _x15 _x18 _x22 _x21
  have h1 : ¬ p 4 6 := fun t => c2300 h _x10 _x8 _x18 _x22 _x21 t
  exact c1127 h _x4 _x3 _x20 _x11 h0 h1
theorem c5558 (_x10 : p 1 4) (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5556 h t _x17 _x5 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h0
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h0 _x25 _x22 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c371 h h2 h1 t _x17 _x26 h3)
  have h5 : ¬ p 5 7 := fun t => c532 h _x5 _x2 h4 _x9 _x22 t
  have h6 : ¬ p 0 4 := fun t => c292 h t _x2 h4 _x9 _x22 _x25
  have h7 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1853 h h7 h2 h3 _x26 _x17 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c1849 h h7 h2 t _x17 _x26 h5)
  have h10 : ¬ p 1 5 := fun t => c562 h _x5 _x2 h8 _x22 _x9 t
  have h11 : ¬ p 4 5 := fun t => c1642 h _x5 _x2 h9 _x22 _x25 t
  have h12 : ¬ p 3 6 := fun t => c5557 h t h10 h8 _x10 h6 h4 h3 h0 _x22 h2
  have h13 : p 1 6 := Classical.byContradiction (fun t => c1095 h h6 h1 t h12 h3 h11)
  have h14 : p 4 6 := Classical.byContradiction (fun t => c1083 h h6 h1 h10 h3 h12 t)
  exact c2320 h h13 _x9 _x22 h8 h0 h14
theorem c5559 (_x17 : ¬ p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5556 h t _x17 _x5 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h1
  have h3 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h1 _x25 _x22 t
  have h4 : p 1 2 := Classical.byContradiction (fun t => c371 h h0 h2 t _x17 _x26 h3)
  have h5 : ¬ p 0 4 := fun t => c292 h t _x2 h4 _x9 _x22 _x25
  have h6 : ¬ p 5 7 := fun t => c532 h _x5 _x2 h4 _x9 _x22 t
  have h7 : ¬ p 1 4 := fun t => c5558 h t _x17 _x5 _x25 _x22 _x9 _x26 _x2
  have h8 : p 4 6 := Classical.byContradiction (fun t => c1079 h h0 h2 h7 t _x26 h3)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1131 h h5 h0 h3 _x26 t h7)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1251 h h5 h0 h3 h6 t h7)
  have h11 : ¬ p 0 6 := fun t => c940 h t _x2 h4 h10 _x25 h8
  have h12 : ¬ p 2 7 := fun t => c2320 h h9 _x9 _x22 t h1 h8
  exact c1855 h h11 h0 h3 h6 h12 _x17
theorem c5560 (_x4 : p 0 4) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h3 : ¬ p 5 7 := fun t => c1264 h _x5 _x4 _x10 _x9 _x22 t
  have h4 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h0 t _x9 _x10
  have h5 : ¬ p 1 5 := fun t => c1284 h _x5 _x4 _x25 _x22 _x9 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2593 h h2 _x15 t h4 _x26 h3)
  have h7 : ¬ p 1 6 := fun t => c198 h _x4 _x2 h0 t _x9 h6
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1401 h t h1 h4 h7 h5 h3)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c2481 h h7 h5 h3 h2 _x15 t)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c2409 h h7 h5 h3 h2 t h4)
  exact c1806 h h8 _x4 h9 h0 h10 _x22
theorem c5561 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x11 : ¬ p 1 5) (_x4 : ¬ p 0 4) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1707 h _x4 _x3 t _x27 _x18 _x15)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c825 h _x4 t _x11 _x27 _x18 _x15)
  exact c1198 h _x5 h1 _x10 _x25 _x22 h0
theorem c5562 (_x18 : p 2 7) (_x11 : ¬ p 1 5) (_x4 : ¬ p 0 4) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c2316 h _x10 _x9 t _x17 _x18 _x25
  have h1 : ¬ p 4 6 := fun t => c2322 h _x10 _x9 _x22 _x18 _x17 t
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1595 h _x4 _x3 h0 _x26 t _x15)
  have h3 : ¬ p 4 5 := fun t => c2240 h _x10 _x9 _x22 _x18 h2 t
  have h4 : ¬ p 0 1 := fun t => c814 h _x5 t _x10 _x25 _x18 h2
  exact c1087 h _x3 h4 _x11 h3 h1 h0
theorem c5563 (_x11 : ¬ p 1 5) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c5560 h t _x10 _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 2 7 := fun t => c5562 h t _x11 h0 _x10 _x15 h1 _x5 _x25 _x22 _x9 _x26 h2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5561 h h3 t _x11 h0 _x10 _x15 _x5 _x25 _x22 h2)
  have h5 : ¬ p 1 2 := fun t => c532 h _x5 _x2 t _x9 _x22 h4
  have h6 : ¬ p 3 6 := fun t => c1836 h _x5 _x2 h1 t _x22 h4
  have h7 : p 3 5 := Classical.byContradiction (fun t => c105 h h0 h2 t _x11 h5 _x15)
  have h8 : p 1 6 := Classical.byContradiction (fun t => c225 h h0 h2 h6 t h5 _x15)
  exact c438 h _x5 _x2 h1 h8 _x9 h7
theorem c5564 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 4 := fun t => c5560 h t _x10 _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h3 : p 1 5 := Classical.byContradiction (fun t => c5563 h t _x10 _x15 _x5 _x25 _x22 _x9 _x26 _x2)
  have h4 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t _x22 _x9 h3
  have h5 : ¬ p 4 6 := fun t => c754 h _x5 _x2 h0 t _x10 h3
  have h6 : ¬ p 3 6 := fun t => c442 h _x5 _x2 h0 t _x9 h3
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1789 h t h1 h6 h5 _x15 h4)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1595 h h2 h1 h6 _x26 t _x15)
  exact c550 h h7 _x2 h8 h3 _x9 _x22
theorem c5565 (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5564 h t _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h4 : ¬ p 3 6 := fun t => c1764 h _x4 _x2 h1 t _x22 _x25
  have h5 : ¬ p 1 5 := fun t => c1284 h _x5 _x4 _x25 _x22 _x9 t
  have h6 : p 3 4 := Classical.byContradiction (fun t => c2055 h h5 h3 _x15 t h4 _x26)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c2127 h h5 h0 _x15 t h4 _x26)
  have h8 : ¬ p 1 6 := fun t => c198 h _x4 _x2 h1 t _x9 h6
  have h9 : ¬ p 2 5 := fun t => c1740 h _x5 _x4 _x25 _x22 h7 t
  have h10 : ¬ p 1 7 := fun t => c304 h _x4 _x2 h7 _x9 t _x25
  have h11 : ¬ p 5 7 := fun t => c1636 h _x5 _x2 h7 h6 _x25 t
  have h12 : p 0 7 := Classical.byContradiction (fun t => c1401 h t h2 h4 h8 h5 h11)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c2489 h h10 h8 t _x15 h9 h11)
  exact c1806 h h12 _x4 h13 h1 h7 _x22
theorem c5566 (_x18 : ¬ p 2 7) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x17 : p 2 6) (_x5 : p 0 5) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 _x18 _x27 _x26)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1707 h _x4 h0 t _x27 _x18 _x15)
  exact c438 h _x5 _x2 _x17 h1 _x9 h2
theorem c5567 (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x27 : ¬ p 5 7) (_x21 : p 3 6) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x17 : p 2 6) (_x5 : p 0 5) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1465 h t _x4 _x10 _x12 _x26 _x27)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1131 h _x4 _x3 t _x26 _x12 _x10)
  exact c1874 h h0 _x5 h1 _x21 _x17 _x18
theorem c5568 (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c5565 h t _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 1 4 := fun t => c5564 h t _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 5 7 := fun t => c1836 h _x5 _x2 h2 _x21 _x22 t
  have h5 : p 2 7 := Classical.byContradiction (fun t => c5566 h t h4 h0 h1 _x15 h2 _x5 _x9 _x26 _x2)
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5567 h t h5 h4 _x21 h0 h1 h2 _x5 _x26 h3)
  have h7 : ¬ p 3 5 := fun t => c438 h _x5 _x2 h2 h6 _x9 t
  have h8 : ¬ p 0 7 := fun t => c634 h t _x2 h2 h6 _x9 _x22
  have h9 : ¬ p 3 4 := fun t => c2312 h h6 _x9 t _x25 h5 h2
  have h10 : ¬ p 0 1 := fun t => c616 h _x2 t h6 _x21 _x22 h5
  exact c1189 h h8 h10 h1 h9 h7 h4
theorem c5569 (_x15 : ¬ p 2 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 4 := fun t => c5564 h t _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 4 := fun t => c5565 h t _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 3 6 := fun t => c5568 h t _x15 _x5 _x25 _x22 _x9 _x26 _x2
  have h5 : p 1 5 := Classical.byContradiction (fun t => c1139 h h3 h1 h4 _x26 t h2)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1595 h h3 h1 h4 _x26 t _x15)
  have h7 : ¬ p 2 7 := fun t => c562 h _x5 _x2 t _x22 _x9 h5
  have h8 : ¬ p 0 7 := fun t => c550 h t _x2 h6 h5 _x9 _x22
  have h9 : p 5 7 := Classical.byContradiction (fun t => c5566 h h7 t h3 h2 _x15 h0 _x5 _x9 _x26 _x2)
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1789 h h8 h1 h4 t _x15 h7)
  exact c1908 h _x5 _x2 h0 h10 _x25 h9
theorem c5570 (_x10 : p 1 4) (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5569 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h1 h0
  have h3 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h1 _x25 _x22 t
  have h4 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h1
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 0 7 := fun t => c310 h t _x2 h1 _x10 _x9 _x22
  have h7 : p 1 7 := Classical.byContradiction (fun t => c1397 h h6 h5 h3 _x26 h2 t)
  have h8 : ¬ p 5 7 := fun t => c856 h _x5 _x2 h1 _x10 h7 t
  have h9 : ¬ p 3 6 := fun t => c2314 h h7 _x9 t h0 h1 _x25
  exact c1377 h h6 h4 h2 h9 h3 h8
theorem c5571 (_x5 : p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5559 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5569 h t _x5 _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h2
  have h4 : ¬ p 3 5 := fun t => c1654 h _x5 _x2 h2 _x25 _x22 t
  have h5 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h2 h1
  have h6 : ¬ p 1 4 := fun t => c5570 h t _x5 _x25 _x22 _x9 _x26 _x2
  have h7 : p 4 6 := Classical.byContradiction (fun t => c1079 h h0 h3 h6 t _x26 h4)
  have h8 : p 0 4 := Classical.byContradiction (fun t => c1131 h t h0 h4 _x26 h5 h6)
  have h9 : ¬ p 5 7 := fun t => c1908 h _x5 _x2 h1 h7 _x25 t
  have h10 : ¬ p 1 2 := fun t => c2296 h _x9 t h1 h7 _x25 _x22
  have h11 : ¬ p 3 6 := fun t => c1764 h h8 _x2 h1 t _x22 _x25
  have h12 : p 2 5 := Classical.byContradiction (fun t => c367 h h0 h3 h10 t _x26 h11)
  have h13 : p 0 7 := Classical.byContradiction (fun t => c1377 h t h3 h5 h11 h4 h9)
  exact c1942 h h13 _x5 h12 h1 h7 _x25
theorem c5572 (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h1 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h2 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 3 6 := Classical.byContradiction (fun t => c1859 h h2 h3 t _x17 h1 _x27)
  have h5 : ¬ p 0 6 := fun t => c4463 h _x25 h0 _x26 t h4 _x10 _x9 _x17 h2 _x4
  have h6 : p 3 5 := Classical.byContradiction (fun t => c1855 h h5 h3 t _x27 h1 _x17)
  have h7 : p 1 5 := Classical.byContradiction (fun t => c4340 h h5 t h4 h1 _x27 _x17 _x22 _x15 h2 _x4)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1851 h h5 h3 t h1 _x27 _x26)
  exact c68 h _x4 _x2 h8 h6 h7 _x10
theorem c5573 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1575 h _x5 h0 t _x15 _x17 _x26)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c467 h _x5 h0 t _x17 _x8 _x11)
  have h3 : ¬ p 0 6 := fun t => c4499 h _x25 _x26 _x11 t _x18 h2 _x10 _x9 _x27 _x17 _x15 _x5 _x4 _x2
  have h4 : p 1 7 := Classical.byContradiction (fun t => c1031 h h3 _x5 _x11 t _x18 _x17)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1053 h t h3 _x26 _x11 _x8 _x18)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c453 h h3 h0 t _x8 _x11 _x26)
  exact c306 h h5 _x2 h6 h1 _x10 h4
theorem c5574 (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1575 h h0 h1 t _x15 _x17 _x26)
  have h3 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h4 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5572 h t _x4 _x17 _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h6 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t h5 _x22 h2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c5573 h t h5 h4 h3 _x4 _x17 _x10 _x15 h0 _x25 _x9 _x26 _x2)
  have h8 : ¬ p 0 7 := fun t => c1270 h t _x4 h2 _x9 h7 h5
  have h9 : ¬ p 0 1 := fun t => c1210 h _x4 t h7 h5 _x22 h2
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1951 h h8 h0 _x26 t _x15 h3)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1853 h h8 h1 t _x26 _x17 h3)
  have h12 : p 1 6 := Classical.byContradiction (fun t => c997 h h8 h9 t _x26 h6 h3)
  have h13 : p 3 6 := Classical.byContradiction (fun t => c1861 h h8 h1 t _x26 h6 h3)
  have h14 : p 2 3 := Classical.byContradiction (fun t => c5546 h h13 t h5 h9 h11 h7 _x10 _x15 _x25 _x22 h1)
  exact c184 h _x4 _x2 h14 _x9 h12 h10
theorem c5575 (_x27 : ¬ p 5 7) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 4 := fun t => c5574 h t _x17 _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h2 : p 3 5 := Classical.byContradiction (fun t => c1587 h h1 h0 t _x26 _x17 _x15)
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1575 h h3 h0 t _x15 _x17 _x26)
  have h5 : p 0 7 := Classical.byContradiction (fun t => c1921 h t h1 _x15 _x17 _x26 _x27)
  have h6 : ¬ p 2 3 := fun t => c302 h h5 _x2 t _x9 _x10 _x25
  have h7 : ¬ p 1 2 := fun t => c290 h h5 _x2 t _x9 h4 _x25
  have h8 : p 1 7 := Classical.byContradiction (fun t => c575 h h3 h0 h6 h7 t _x27)
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1563 h h3 h0 h6 _x15 t _x26)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c1571 h h1 h0 h6 _x17 _x26 t)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c455 h h3 h0 h6 h7 t _x26)
  exact c2564 h h8 h11 h9 h10 h2 _x22
theorem c5576 (_x11 : ¬ p 1 5) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1587 h _x4 h0 t _x26 _x17 _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c705 h _x4 t _x11 _x26 _x17 _x15)
  have h3 : p 1 6 := Classical.byContradiction (fun t => c771 h _x5 _x4 _x15 _x17 t _x11)
  have h4 : ¬ p 2 5 := fun t => c816 h _x2 h2 _x10 _x25 _x27 t
  have h5 : ¬ p 3 6 := fun t => c2540 h h3 _x10 _x25 _x27 h1 t
  exact c1595 h _x4 h0 h5 _x26 h4 _x15
theorem c5577 (_x21 : p 3 6) (_x11 : p 1 5) (_x27 : p 5 7) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 1 6 := fun t => c2540 h t _x10 _x25 _x27 _x20 _x21
  have h1 : ¬ p 4 6 := fun t => c2508 h _x11 _x9 _x21 t _x25 _x27
  have h2 : p 1 2 := Classical.byContradiction (fun t => c767 h _x5 _x4 _x15 t h0 _x26)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c1563 h _x5 _x3 t _x15 h1 _x26)
  exact c2168 h _x10 h2 h3 _x20 _x27 _x25
theorem c5578 (_x11 : p 1 5) (_x27 : p 5 7) (_x3 : ¬ p 0 3) (_x20 : p 3 5) (_x4 : ¬ p 0 4) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) : False := by
  have h0 : ¬ p 3 6 := fun t => c5577 h t _x11 _x27 _x20 _x4 _x10 _x15 _x5 _x25 _x9 _x26 _x3
  have h1 : p 2 3 := Classical.byContradiction (fun t => c1599 h _x5 _x4 _x15 t h0 _x26)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1595 h _x4 _x3 h0 _x26 t _x15)
  exact c2216 h _x10 _x9 h1 h2 _x27 _x25
theorem c5579 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 4 := fun t => c5574 h t _x17 _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1587 h h2 h1 t _x26 _x17 _x15)
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5575 h t _x17 _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c5576 h t h4 h2 _x17 _x10 _x15 h0 _x25 _x26 _x2)
  exact c5578 h h5 h4 h1 h3 h2 _x10 _x15 h0 _x25 _x9 _x26
theorem c5580 (_x27 : ¬ p 5 7) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x17 : p 2 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 3 6 := fun t => c202 h _x4 _x2 _x17 t _x9 _x10
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1695 h _x5 h1 t _x15 _x18 _x27)
  have h3 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t _x9 h2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c465 h _x5 h1 h0 h3 _x8 t)
  have h5 : p 3 5 := Classical.byContradiction (fun t => c2373 h h3 _x8 _x18 _x27 t h0)
  exact c82 h _x4 _x2 h4 h5 _x9 _x10
theorem c5581 (_x19 : p 3 4) (_x27 : p 5 7) (_x8 : ¬ p 1 2) (_x21 : ¬ p 3 6) (_x4 : p 0 4) (_x17 : p 2 6) (_x5 : ¬ p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 1 6 := fun t => c198 h _x4 _x2 _x17 t _x9 _x19
  have h2 : ¬ p 2 5 := fun t => c1666 h _x4 _x2 t _x27 _x22 _x19
  exact c465 h _x5 h0 _x21 h1 _x8 h2
theorem c5582 (_x20 : ¬ p 3 5) (_x19 : ¬ p 3 4) (_x8 : ¬ p 1 2) (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 0 7 := Classical.byContradiction (fun t => c1747 h t _x5 _x20 _x19 _x15 _x18)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2053 h t _x8 _x15 _x19 _x20 _x26)
  exact c634 h h0 _x2 _x17 h1 _x9 _x22
theorem c5583 (_x4 : p 0 4) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5579 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h4 : ¬ p 3 6 := fun t => c202 h _x4 _x2 h0 t _x9 _x10
  have h5 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h6 : p 5 7 := Classical.byContradiction (fun t => c5580 h t h5 h3 _x4 h0 _x10 _x15 h1 _x9 _x2)
  have h7 : ¬ p 3 4 := fun t => c5581 h t h6 h5 h4 _x4 h0 h1 _x22 _x9 _x2
  have h8 : p 1 5 := Classical.byContradiction (fun t => c2055 h t h5 _x15 h7 h4 _x26)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c5582 h t h7 h5 h3 h0 _x15 h1 _x22 _x9 _x26 _x2)
  have h10 : ¬ p 2 5 := fun t => c82 h _x4 _x2 t h9 _x9 _x10
  have h11 : ¬ p 0 1 := fun t => c1204 h _x4 t h8 h9 _x22 _x25
  exact c367 h h2 h11 h5 h10 _x26 h4
theorem c5584 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c5583 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5579 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 1 2 := fun t => c2292 h _x10 t h1 _x21 _x22 _x25
  have h5 : ¬ p 2 7 := fun t => c2316 h _x10 _x9 _x21 h1 t _x25
  have h6 : p 1 7 := Classical.byContradiction (fun t => c887 h h2 h0 _x15 h4 t _x27)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c767 h h2 h0 _x15 h4 t _x26)
  have h8 : p 3 5 := Classical.byContradiction (fun t => c1707 h h0 h3 t _x27 h5 _x15)
  have h9 : ¬ p 0 7 := fun t => c638 h t _x2 h1 _x21 _x9 h6
  have h10 : ¬ p 0 1 := fun t => c624 h _x2 t h6 _x22 _x21 h1
  have h11 : ¬ p 4 5 := fun t => c2560 h h6 h7 _x21 h8 t _x25
  exact c793 h h9 h10 h4 _x15 h11 _x27
theorem c5585 (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c5583 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5579 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : ¬ p 3 6 := fun t => c5584 h t _x27 _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1599 h h2 h0 _x15 t h4 _x26)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1595 h h0 h3 h4 _x26 t _x15)
  have h7 : ¬ p 1 6 := fun t => c2340 h t _x10 _x25 _x22 h5 h1
  have h8 : ¬ p 0 7 := fun t => c302 h t _x2 h5 _x9 _x10 _x25
  have h9 : ¬ p 1 5 := fun t => c2268 h t _x10 _x25 _x22 h5 h6
  exact c1401 h h8 h3 h4 h7 h9 _x27
theorem c5586 (_x21 : p 3 6) (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5585 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 4 := fun t => c5583 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5579 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 1 2 := fun t => c2292 h _x10 t h2 _x21 _x22 _x25
  have h6 : ¬ p 2 7 := fun t => c2316 h _x10 _x9 _x21 h2 t _x25
  have h7 : p 1 6 := Classical.byContradiction (fun t => c767 h h3 h1 _x15 h5 t _x26)
  have h8 : ¬ p 0 7 := fun t => c634 h t _x2 h2 h7 _x9 _x22
  have h9 : ¬ p 3 5 := fun t => c2540 h h7 _x10 _x25 h0 t _x21
  have h10 : ¬ p 4 5 := fun t => c2528 h h7 _x10 t h0 _x22 _x21
  exact c1705 h h8 h4 h9 h10 _x15 h6
theorem c5587 (_x10 : p 1 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 0 4 := fun t => c5583 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h3 : p 5 7 := Classical.byContradiction (fun t => c5585 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2)
  have h4 : ¬ p 3 6 := fun t => c5586 h t _x10 _x15 _x25 _x22 _x9 _x26 _x2
  have h5 : p 2 3 := Classical.byContradiction (fun t => c1599 h h0 h2 _x15 t h4 _x26)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c1595 h h2 h1 h4 _x26 t _x15)
  exact c2216 h _x10 _x9 h5 h6 h3 _x25
theorem c5588 (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1575 h _x5 h0 t _x15 _x17 _x26)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c687 h _x5 t _x10 _x15 _x17 _x26)
  have h3 : p 1 7 := Classical.byContradiction (fun t => c2449 h t _x10 _x15 _x17 _x26 _x27)
  have h4 : ¬ p 2 7 := fun t => c260 h _x2 h2 _x9 h1 _x25 t
  have h5 : ¬ p 2 3 := fun t => c288 h _x2 h2 h3 _x25 h1 t
  have h6 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 h4 _x27 _x26)
  have h7 : p 0 7 := Classical.byContradiction (fun t => c1849 h t h0 h5 _x17 _x26 _x27)
  have h8 : p 0 6 := Classical.byContradiction (fun t => c1851 h t h0 h5 h4 _x27 _x26)
  exact c1358 h h7 h8 h6 _x9 h1 _x25
theorem c5589 (_x18 : ¬ p 2 7) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 1 6 := Classical.byContradiction (fun t => c2451 h t _x10 _x15 _x18 _x27 _x26)
  have h2 : p 3 4 := Classical.byContradiction (fun t => c1695 h _x5 h0 t _x15 _x18 _x27)
  exact c198 h _x4 _x2 _x17 h1 _x9 h2
theorem c5590 (_x12 : ¬ p 1 6) (_x18 : p 2 7) (_x21 : ¬ p 3 6) (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1119 h _x5 h0 t _x10 _x12 _x26)
  have h2 : p 1 7 := Classical.byContradiction (fun t => c1403 h _x5 h0 _x21 _x12 t _x27)
  exact c318 h _x4 _x2 _x18 h2 _x9 h1
theorem c5591 (_x27 : ¬ p 5 7) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5588 h t _x27 h0 _x15 h1 _x25 _x9 _x26 _x2)
  have h3 : ¬ p 3 6 := fun t => c1764 h _x4 _x2 h2 t _x22 _x25
  have h4 : p 2 7 := Classical.byContradiction (fun t => c5589 h t h2 _x27 _x4 h0 _x15 h1 _x9 _x26 _x2)
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5590 h t h4 h3 _x27 _x4 h0 h1 _x9 _x26 _x2)
  have h6 : ¬ p 0 7 := fun t => c634 h t _x2 h2 h5 _x9 _x22
  have h7 : ¬ p 0 6 := fun t => c644 h t _x2 h4 _x22 _x9 h5
  have h8 : ¬ p 3 4 := fun t => c2312 h h5 _x9 t _x25 h4 h2
  have h9 : ¬ p 1 7 := fun t => c948 h _x4 _x2 h2 h5 t _x25
  exact c1363 h h6 h7 h3 h8 h0 h9
theorem c5592 (_x17 : ¬ p 2 6) (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5591 h t _x4 _x15 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h2 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 3 4 := Classical.byContradiction (fun t => c1575 h h2 h3 t _x15 _x17 _x26)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c687 h h2 t h1 _x15 _x17 _x26)
  have h6 : ¬ p 4 5 := fun t => c1188 h _x4 h5 _x9 _x22 h0 t
  have h7 : ¬ p 3 5 := fun t => c1184 h _x4 h5 _x9 t h0 _x25
  have h8 : ¬ p 2 7 := fun t => c260 h _x2 h5 _x9 h4 _x25 t
  have h9 : p 3 6 := Classical.byContradiction (fun t => c1589 h h2 h3 t _x17 _x15 h6)
  have h10 : p 0 6 := Classical.byContradiction (fun t => c1585 h t h3 h7 h6 _x15 _x17)
  have h11 : p 1 7 := Classical.byContradiction (fun t => c2453 h t h1 h6 _x26 _x17 h8)
  exact c1354 h h10 _x4 _x25 h11 _x9 h9
theorem c5593 (_x4 : p 0 4) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5591 h t _x4 _x15 _x25 _x22 _x9 _x26 _x2)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5592 h t _x4 _x15 _x25 _x22 _x9 _x26 _x2)
  have h6 : ¬ p 3 6 := fun t => c1764 h _x4 _x2 h5 t _x22 _x25
  have h7 : ¬ p 3 4 := fun t => c5581 h t h4 h3 h6 _x4 h5 h1 _x22 _x9 _x2
  have h8 : p 2 5 := Classical.byContradiction (fun t => c101 h h1 h2 h7 h0 h3 t)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c1119 h h1 h2 h7 h0 t _x26)
  exact c2396 h h9 _x9 _x22 h4 h8 h5
theorem c5594 (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1119 h _x5 h0 t _x10 _x12 _x26)
  have h2 : p 0 7 := Classical.byContradiction (fun t => c1465 h t _x4 _x10 _x12 _x26 _x27)
  exact c1762 h h2 _x2 _x17 _x21 h1 _x25
theorem c5595 (_x18 : ¬ p 2 7) (_x21 : p 3 6) (_x17 : p 2 6) (_x27 : ¬ p 5 7) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 5 := Classical.byContradiction (fun t => c1707 h _x4 h0 t _x27 _x18 _x15)
  have h2 : p 0 6 := Classical.byContradiction (fun t => c1923 h t _x4 _x15 _x18 _x27 _x26)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c879 h _x5 _x4 _x10 t _x18 _x27)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c4423 h t _x9 _x21 _x18 _x27 _x17 _x10 _x22 _x15 _x5 _x2)
  exact c414 h h2 _x2 h3 h4 h1 _x21
theorem c5596 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 6 := Classical.byContradiction (fun t => c5588 h t _x27 h1 _x15 h0 _x25 _x9 _x26 _x2)
  have h3 : ¬ p 0 4 := fun t => c5593 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : p 1 6 := Classical.byContradiction (fun t => c5594 h t _x21 h2 _x27 h3 h1 h0 _x25 _x26 _x2)
  have h6 : ¬ p 0 7 := fun t => c634 h t _x2 h2 h5 _x9 _x22
  have h7 : p 2 7 := Classical.byContradiction (fun t => c5595 h t _x21 h2 _x27 h3 h1 _x15 h0 _x22 _x9 _x26 _x2)
  have h8 : ¬ p 3 4 := fun t => c2312 h h5 _x9 t _x25 h7 h2
  have h9 : p 2 5 := Classical.byContradiction (fun t => c1693 h h6 h4 h8 _x15 t _x27)
  have h10 : p 1 5 := Classical.byContradiction (fun t => c1237 h h6 h4 h8 h1 t _x27)
  exact c2400 h h5 h10 h9 h7 _x22 _x21
theorem c5597 (_x27 : ¬ p 5 7) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c5593 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h2 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h4 : p 2 6 := Classical.byContradiction (fun t => c5588 h t _x27 h1 _x15 h2 _x25 _x9 _x26 _x2)
  have h5 : ¬ p 3 6 := fun t => c5596 h t _x27 _x15 _x25 _x22 _x9 _x26 _x2
  have h6 : p 1 5 := Classical.byContradiction (fun t => c1139 h h0 h3 h5 _x26 t h1)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c1599 h h2 h0 _x15 t h5 _x26)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c1595 h h0 h3 h5 _x26 t _x15)
  have h9 : ¬ p 0 7 := fun t => c550 h t _x2 h8 h6 _x9 _x22
  have h10 : p 1 6 := Classical.byContradiction (fun t => c1465 h h9 h0 h1 t _x26 _x27)
  have h11 : p 3 4 := Classical.byContradiction (fun t => c1993 h h9 h0 t h5 _x26 _x27)
  have h12 : ¬ p 1 7 := fun t => c2342 h t h10 h4 h7 h11 _x25
  have h13 : ¬ p 4 6 := fun t => c2150 h h10 h6 h8 h7 h11 t
  exact c1333 h h9 h3 h5 h13 h1 h12
theorem c5598 (_x17 : ¬ p 2 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5597 h t _x15 _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 4 := fun t => c5593 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h2 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : p 3 4 := Classical.byContradiction (fun t => c1575 h h3 h4 t _x15 _x17 _x26)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c687 h h3 t h2 _x15 _x17 _x26)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1587 h h1 h4 t _x26 _x17 _x15)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c759 h h3 h1 h2 t _x17 _x26)
  have h9 : ¬ p 2 5 := fun t => c504 h _x2 h6 _x9 _x22 h0 t
  have h10 : ¬ p 2 7 := fun t => c260 h _x2 h6 _x9 h5 _x25 t
  have h11 : ¬ p 0 7 := fun t => c530 h t _x2 h8 _x9 h7 h0
  have h12 : p 1 6 := Classical.byContradiction (fun t => c763 h h3 h1 h2 t _x17 h9)
  have h13 : p 4 6 := Classical.byContradiction (fun t => c1933 h h11 h1 t _x26 h9 h10)
  have h14 : p 1 5 := Classical.byContradiction (fun t => c881 h h11 h1 h2 t h9 h10)
  exact c2554 h h12 h14 h0 _x22 h5 h13
theorem c5599 (_x12 : ¬ p 1 6) (_x21 : p 3 6) (_x17 : p 2 6) (_x27 : p 5 7) (_x4 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : p 3 4 := Classical.byContradiction (fun t => c1119 h _x5 h0 t _x10 _x12 _x26)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c767 h _x5 _x4 _x15 t _x12 _x26)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c1131 h _x4 h0 t _x26 _x12 _x10)
  have h4 : ¬ p 0 7 := fun t => c1762 h t _x2 _x17 _x21 h1 _x25
  have h5 : ¬ p 2 5 := fun t => c2628 h _x17 t _x27 _x25 h1 _x21
  have h6 : ¬ p 1 5 := fun t => c2364 h t h2 _x17 _x21 _x22 _x27
  have h7 : ¬ p 1 7 := fun t => c2362 h t h2 _x17 _x21 h3 _x27
  exact c889 h h4 _x4 _x15 h5 h6 h7
theorem c5600 (_x21 : p 3 6) (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c5598 h t _x15 _x25 _x22 _x9 _x26 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5597 h t _x15 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 4 := fun t => c5593 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : p 1 6 := Classical.byContradiction (fun t => c5599 h t _x21 h0 h1 h2 h3 _x15 h4 _x25 _x22 _x26 _x2)
  have h7 : ¬ p 0 7 := fun t => c634 h t _x2 h0 h6 _x9 _x22
  have h8 : ¬ p 2 5 := fun t => c2396 h h6 _x9 _x22 h1 t h0
  have h9 : p 1 7 := Classical.byContradiction (fun t => c907 h h7 h4 h8 _x15 h3 t)
  have h10 : ¬ p 0 1 := fun t => c624 h _x2 t h9 _x22 _x21 h0
  have h11 : p 0 6 := Classical.byContradiction (fun t => c685 h t h10 h3 _x15 h8 _x26)
  have h12 : p 3 5 := Classical.byContradiction (fun t => c27 h h5 h10 h3 _x15 h8 t)
  have h13 : ¬ p 2 7 := fun t => c644 h h11 _x2 t _x22 _x9 h6
  have h14 : ¬ p 1 2 := fun t => c628 h h11 _x2 t h9 _x22 _x21
  have h15 : ¬ p 4 5 := fun t => c2560 h h9 h6 _x21 h12 t _x25
  exact c909 h h7 h4 h15 h3 h14 h13
theorem c5601 (_x15 : ¬ p 2 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h2 : ¬ p 1 4 := fun t => c5587 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h3 : ¬ p 0 4 := fun t => c5593 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5597 h t _x15 _x25 _x22 _x9 _x26 _x2)
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5598 h t _x15 _x25 _x22 _x9 _x26 _x2)
  have h6 : ¬ p 3 6 := fun t => c5600 h t _x15 _x25 _x22 _x9 _x26 _x2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1139 h h3 h1 h6 _x26 t h2)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c1599 h h0 h3 _x15 t h6 _x26)
  have h9 : ¬ p 1 6 := fun t => c2412 h t h7 h4 _x22 h8 h5
  have h10 : p 3 4 := Classical.byContradiction (fun t => c1119 h h0 h1 t h2 h9 _x26)
  have h11 : p 1 2 := Classical.byContradiction (fun t => c767 h h0 h3 _x15 t h9 _x26)
  exact c2164 h h7 h11 h8 h10 _x25 h4
theorem c5602 (_x4 : p 0 4) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h2 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h0
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 2 7 := fun t => c322 h _x4 _x2 t _x22 _x9 _x10
  have h5 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h6 : p 0 6 := Classical.byContradiction (fun t => c987 h t h2 h5 h4 _x27 _x26)
  have h7 : p 1 6 := Classical.byContradiction (fun t => c1037 h h1 h3 _x26 t h5 h4)
  exact c1356 h h6 _x4 _x25 _x22 _x9 h7
theorem c5603 (_x21 : p 3 6) (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x27 : ¬ p 5 7) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x3 : ¬ p 0 3) : False := by
  have h0 : ¬ p 1 6 := fun t => c2288 h t _x8 _x15 _x25 _x22 _x21
  have h1 : p 2 7 := Classical.byContradiction (fun t => c995 h _x5 _x1 h0 _x17 t _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c993 h _x7 _x1 h0 _x17 t _x27)
  have h3 : ¬ p 3 5 := fun t => c2232 h _x10 _x9 t h2 h1 _x25
  have h4 : ¬ p 4 6 := fun t => c2304 h _x9 _x8 h1 _x25 t _x21
  have h5 : ¬ p 1 5 := fun t => c2242 h t _x9 _x22 _x25 _x15 h2
  exact c1127 h _x4 _x3 h3 h5 h0 h4
theorem c5604 (_x8 : p 1 2) (_x17 : ¬ p 2 6) (_x3 : ¬ p 0 3) (_x4 : ¬ p 0 4) (_x27 : ¬ p 5 7) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) : False := by
  have h0 : ¬ p 3 6 := fun t => c5603 h t _x8 _x17 _x4 _x27 _x7 _x10 _x1 _x15 _x5 _x25 _x22 _x9 _x3
  have h1 : p 2 7 := Classical.byContradiction (fun t => c1859 h _x5 _x3 h0 _x17 t _x27)
  have h2 : p 2 5 := Classical.byContradiction (fun t => c1857 h _x7 _x3 h0 _x17 t _x27)
  have h3 : ¬ p 3 5 := fun t => c2232 h _x10 _x9 t h2 h1 _x25
  have h4 : p 1 6 := Classical.byContradiction (fun t => c1377 h _x7 _x1 t h0 h3 _x27)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c2001 h _x7 _x4 t h0 h3 _x27)
  exact c2320 h h4 _x9 _x22 h1 _x15 h5
theorem c5605 (_x17 : ¬ p 2 6) (_x4 : ¬ p 0 4) (_x27 : ¬ p 5 7) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x15 : p 2 4) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c985 h _x7 _x1 t _x17 _x26 _x27)
  exact c5604 h h0 _x17 _x3 _x4 _x27 _x7 _x10 _x1 _x15 _x5 _x25 _x22 _x9
theorem c5606 (_x21 : p 3 6) (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h2
  have h4 : ¬ p 0 7 := fun t => c310 h t _x2 h2 _x10 _x9 _x22
  have h5 : ¬ p 0 4 := fun t => c5602 h t _x27 _x10 _x25 _x22 _x9 _x26 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5605 h t h5 _x27 h4 _x10 h3 h2 h1 _x25 _x22 _x9 _x26 h0)
  have h7 : ¬ p 0 6 := fun t => c1760 h t _x2 h2 _x25 _x22 _x21
  have h8 : ¬ p 1 2 := fun t => c2292 h _x10 t h6 _x21 _x22 _x25
  have h9 : ¬ p 2 7 := fun t => c2316 h _x10 _x9 _x21 h6 t _x25
  exact c987 h h7 h3 h8 h9 _x27 _x26
theorem c5607 (_x27 : ¬ p 5 7) (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h2 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h0
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 0 4 := fun t => c5602 h t _x27 _x10 _x25 _x22 _x9 _x26 _x2
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5605 h t h5 _x27 h1 _x10 h2 h0 h3 _x25 _x22 _x9 _x26 h4)
  have h7 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h0 h6
  have h8 : ¬ p 3 6 := fun t => c5606 h t _x27 _x10 _x25 _x22 _x9 _x26 _x2
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1993 h h1 h5 t h8 _x26 _x27)
  have h10 : p 1 7 := Classical.byContradiction (fun t => c1391 h h4 h2 t _x27 _x26 h8)
  have h11 : p 3 5 := Classical.byContradiction (fun t => c1377 h h1 h2 h7 h8 t _x27)
  have h12 : p 1 5 := Classical.byContradiction (fun t => c1401 h h1 h4 h8 h7 t _x27)
  have h13 : ¬ p 2 5 := fun t => c2272 h h10 h12 t h0 h9 _x22
  have h14 : ¬ p 1 2 := fun t => c2182 h h12 t h0 _x25 _x22 h11
  exact c367 h h4 h2 h14 h13 _x26 h8
theorem c5608 (_x18 : ¬ p 2 7) (_x17 : ¬ p 2 6) (_x16 : ¬ p 2 5) (_x27 : p 5 7) (_x7 : ¬ p 0 7) (_x10 : p 1 4) (_x1 : ¬ p 0 1) (_x25 : p 4 7) (_x26 : ¬ p 5 6) (_x3 : ¬ p 0 3) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c1853 h _x7 _x3 t _x26 _x17 _x18)
  have h1 : p 1 6 := Classical.byContradiction (fun t => c997 h _x7 _x1 t _x26 _x16 _x18)
  have h2 : p 3 6 := Classical.byContradiction (fun t => c1861 h _x7 _x3 t _x26 _x16 _x18)
  exact c2540 h h1 _x10 _x25 _x27 h0 h2
theorem c5609 (_x17 : ¬ p 2 6) (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h1 : p 5 7 := Classical.byContradiction (fun t => c5607 h t _x10 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 2 5 := fun t => c2244 h _x10 _x9 _x22 h1 t h0
  have h3 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h4 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h0
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : p 2 7 := Classical.byContradiction (fun t => c5608 h t _x17 h2 h1 h3 _x10 h4 _x25 _x26 h5)
  have h7 : ¬ p 3 5 := fun t => c2236 h _x10 _x9 t h1 h6 h0
  have h8 : ¬ p 0 4 := fun t => c322 h t _x2 h6 _x22 _x9 _x10
  have h9 : p 4 6 := Classical.byContradiction (fun t => c1583 h h8 h5 h7 h2 _x17 t)
  have h10 : p 1 6 := Classical.byContradiction (fun t => c399 h h5 h4 t _x17 h2 h7)
  exact c2320 h h10 _x9 _x22 h6 h0 h9
theorem c5610 (_x10 : p 1 4) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h0
  have h2 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h3 : ¬ p 0 7 := fun t => c310 h t _x2 h0 _x10 _x9 _x22
  have h4 : p 5 7 := Classical.byContradiction (fun t => c5607 h t _x10 _x25 _x22 _x9 _x26 _x2)
  have h5 : ¬ p 2 5 := fun t => c2244 h _x10 _x9 _x22 h4 t h0
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5609 h t _x10 _x25 _x22 _x9 _x26 _x2)
  have h7 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h0 h6
  have h8 : p 2 7 := Classical.byContradiction (fun t => c997 h h3 h1 h7 _x26 h5 t)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c405 h h2 h1 h7 _x26 h5 t)
  have h10 : ¬ p 3 6 := fun t => c2316 h _x10 _x9 t h6 h8 _x25
  have h11 : ¬ p 3 5 := fun t => c2236 h _x10 _x9 t h4 h8 h0
  have h12 : ¬ p 0 4 := fun t => c322 h t _x2 h8 _x22 _x9 _x10
  have h13 : ¬ p 4 5 := fun t => c2220 h _x10 _x9 h9 h8 h4 t
  exact c1095 h h12 h1 h7 h10 h11 h13
theorem c5611 (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h1
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h6 : p 0 7 := Classical.byContradiction (fun t => c985 h t h2 h5 _x17 _x26 _x27)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c371 h h4 h2 h5 _x17 _x26 t)
  have h8 : ¬ p 2 5 := fun t => c1722 h h6 _x4 h1 t h7 _x22
  have h9 : p 4 6 := Classical.byContradiction (fun t => c693 h h3 h2 h0 t _x17 h8)
  have h10 : p 3 6 := Classical.byContradiction (fun t => c367 h h4 h2 h5 h8 _x26 t)
  exact c1758 h h6 _x2 h1 h9 h10 _x22
theorem c5612 (_x21 : p 3 6) (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h1 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h2 : ¬ p 0 4 := fun t => c5611 h t _x17 _x27 _x25 _x22 _x9 _x26 _x2
  have h3 : p 1 2 := Classical.byContradiction (fun t => c759 h h0 h2 h1 t _x17 _x26)
  have h4 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 0 6 := fun t => c1760 h t _x2 h4 _x25 _x22 _x21
  have h7 : ¬ p 1 6 := fun t => c2288 h t h3 h4 _x25 _x22 _x21
  have h8 : p 1 7 := Classical.byContradiction (fun t => c1467 h h6 h2 h1 t _x27 _x26)
  have h9 : p 3 4 := Classical.byContradiction (fun t => c1119 h h0 h5 t h1 h7 _x26)
  have h10 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h2 h1 h7 _x26 _x27)
  exact c314 h h10 _x2 h4 h9 _x9 h8
theorem c5613 (_x17 : ¬ p 2 6) (_x27 : ¬ p 5 7) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h1
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : ¬ p 0 4 := fun t => c5611 h t _x17 _x27 _x25 _x22 _x9 _x26 _x2
  have h6 : ¬ p 3 6 := fun t => c5612 h t _x17 _x27 _x25 _x22 _x9 _x26 _x2
  have h7 : p 1 5 := Classical.byContradiction (fun t => c1139 h h5 h4 h6 _x26 t h0)
  have h8 : p 2 7 := Classical.byContradiction (fun t => c1859 h h3 h4 h6 _x17 t _x27)
  have h9 : p 4 5 := Classical.byContradiction (fun t => c1075 h h4 h2 h0 t _x26 h6)
  exact c2238 h h7 _x9 _x22 h8 h1 h9
theorem c5614 (_x4 : p 0 4) (_x27 : ¬ p 5 7) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c5613 h t _x27 _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h0 h1
  have h3 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h0
  have h5 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h6 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h7 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h8 : ¬ p 3 6 := fun t => c1764 h _x4 _x2 h1 t _x22 _x25
  have h9 : ¬ p 2 7 := fun t => c5590 h h2 t h8 _x27 _x4 h3 h5 _x9 _x26 _x2
  have h10 : p 2 3 := Classical.byContradiction (fun t => c455 h h5 h6 t h7 h2 _x26)
  have h11 : p 0 6 := Classical.byContradiction (fun t => c987 h t h4 h7 h9 _x27 _x26)
  exact c1812 h h11 _x4 _x25 _x22 h10 h1
theorem c5615 (_x27 : ¬ p 5 7) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h1 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h2 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h1
  have h3 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h4 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h5 : p 2 6 := Classical.byContradiction (fun t => c5613 h t _x27 _x25 _x22 _x9 _x26 _x2)
  have h6 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h1 h5
  have h7 : ¬ p 0 4 := fun t => c5614 h t _x27 _x25 _x22 _x9 _x26 _x2
  have h8 : p 0 7 := Classical.byContradiction (fun t => c1465 h t h7 h0 h6 _x26 _x27)
  have h9 : p 3 5 := Classical.byContradiction (fun t => c1131 h h7 h4 t _x26 h6 h0)
  have h10 : ¬ p 3 6 := fun t => c5594 h h6 t h5 _x27 h7 h0 h3 _x25 _x26 _x2
  have h11 : ¬ p 4 5 := fun t => c1650 h h8 _x2 h1 t h9 _x22
  exact c1075 h h4 h2 h0 h11 _x26 h10
theorem c5616 (_x4 : p 0 4) (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5615 h t _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h2
  have h4 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h7 : p 3 5 := Classical.byContradiction (fun t => c371 h h5 h3 h6 _x17 _x26 t)
  have h8 : ¬ p 2 5 := fun t => c1660 h _x4 _x2 t h7 _x22 _x25
  have h9 : ¬ p 2 3 := fun t => c1640 h _x4 _x2 t h7 h0 _x25
  have h10 : p 4 6 := Classical.byContradiction (fun t => c693 h h4 h3 h1 t _x17 h8)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c455 h h4 h5 h9 h6 t _x26)
  exact c2504 h h11 _x9 h7 h0 _x25 h10
theorem c5617 (_x17 : ¬ p 2 6) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : p 5 7 := Classical.byContradiction (fun t => c5615 h t _x25 _x22 _x9 _x26 _x2)
  have h1 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h2
  have h4 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h5 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h6 : ¬ p 0 4 := fun t => c5616 h t _x17 _x25 _x22 _x9 _x26 _x2
  have h7 : p 1 2 := Classical.byContradiction (fun t => c759 h h4 h6 h1 t _x17 _x26)
  have h8 : ¬ p 3 5 := fun t => c2184 h _x9 h7 h2 _x25 h0 t
  have h9 : ¬ p 4 5 := fun t => c2180 h _x9 h7 h2 t h0 _x22
  have h10 : p 4 6 := Classical.byContradiction (fun t => c1079 h h5 h3 h1 t _x26 h8)
  have h11 : p 1 6 := Classical.byContradiction (fun t => c1131 h h6 h5 h8 _x26 t h1)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c1571 h h6 h5 t _x17 _x26 h9)
  exact c2284 h h11 h7 h12 _x22 _x25 h10
theorem c5618 (_x4 : p 0 4) (_x19 : p 3 4) (_x17 : p 2 6) (_x27 : p 5 7) (_x5 : ¬ p 0 5) (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c292 h _x4 _x2 t _x9 _x22 _x25
  have h1 : ¬ p 3 6 := fun t => c1764 h _x4 _x2 _x17 t _x22 _x25
  exact c5581 h _x19 _x27 h0 h1 _x4 _x17 _x5 _x22 _x9 _x2
theorem c5619 (_x25 : p 4 7) (_x22 : p 3 7) (_x9 : p 1 3) (_x26 : ¬ p 5 6) (_x2 : p 0 2) : False := by
  have h0 : ¬ p 0 3 := fun t => c5541 h t _x2
  have h1 : ¬ p 0 5 := fun t => c5571 h t _x25 _x22 _x9 _x26 _x2
  have h2 : p 2 4 := Classical.byContradiction (fun t => c5601 h t _x25 _x22 _x9 _x26 _x2)
  have h3 : ¬ p 0 1 := fun t => c264 h _x2 t _x9 _x22 _x25 h2
  have h4 : ¬ p 1 4 := fun t => c5610 h t _x25 _x22 _x9 _x26 _x2
  have h5 : p 5 7 := Classical.byContradiction (fun t => c5615 h t _x25 _x22 _x9 _x26 _x2)
  have h6 : p 2 6 := Classical.byContradiction (fun t => c5617 h t _x25 _x22 _x9 _x26 _x2)
  have h7 : ¬ p 1 6 := fun t => c2324 h t _x9 _x22 _x25 h2 h6
  have h8 : p 3 4 := Classical.byContradiction (fun t => c1119 h h1 h0 t h4 h7 _x26)
  have h9 : ¬ p 0 4 := fun t => c5618 h t h8 h6 h5 h1 _x25 _x22 _x9 _x2
  have h10 : p 3 5 := Classical.byContradiction (fun t => c1131 h h9 h0 t _x26 h7 h4)
  have h11 : ¬ p 3 6 := fun t => c2612 h h6 h2 _x25 h5 h10 t
  have h12 : ¬ p 1 2 := fun t => c2184 h _x9 t h2 _x25 h5 h10
  have h13 : p 1 5 := Classical.byContradiction (fun t => c1139 h h9 h0 h11 _x26 t h4)
  have h14 : p 2 5 := Classical.byContradiction (fun t => c367 h h0 h3 h12 t _x26 h11)
  exact c2242 h h13 _x9 _x22 _x25 h2 h14
theorem c5629 (_x12 : ¬ p 1 6) (_x5 : p 0 5) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x3 : ¬ p 0 3) (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x26 : p 5 6) : False := by
  have h0 : p 2 6 := Classical.byContradiction (fun t => c645 h _x7 _x3 _x9 _x12 t _x18)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c653 h _x7 _x3 _x21 _x12 t _x18)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c1329 h _x7 _x3 _x21 _x12 t _x25)
  exact c760 h _x5 _x4 h2 h1 h0 _x26
theorem c5630 (_x18 : ¬ p 2 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h1 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h2 : p 0 2 := Classical.byContradiction (fun t => c3633 h t _x18 _x4 _x9 _x26 _x27)
  have h3 : ¬ p 0 3 := fun t => c4744 h _x18 _x4 t h2
  have h4 : p 2 5 := Classical.byContradiction (fun t => c3635 h t h3 _x18 _x4 _x9 _x26 _x27)
  have h5 : ¬ p 0 7 := fun t => c3638 h t h3 _x18 _x4 _x9 _x26 _x27
  have h6 : ¬ p 3 6 := fun t => c3620 h t _x18 _x4 _x9 _x26 _x27
  have h7 : p 0 5 := Classical.byContradiction (fun t => c3639 h t h3 _x18 _x4 _x9 _x26 _x27)
  have h8 : p 4 5 := Classical.byContradiction (fun t => c1229 h h5 h3 _x9 h0 t h1)
  have h9 : p 1 6 := Classical.byContradiction (fun t => c5629 h t h7 h6 h5 h3 _x18 _x4 _x9 h1 _x26)
  have h10 : ¬ p 1 4 := fun t => c748 h _x4 h2 h4 _x26 h9 t
  have h11 : ¬ p 1 2 := fun t => c732 h _x4 h2 t h9 _x26 h8
  have h12 : p 3 5 := Classical.byContradiction (fun t => c1245 h h5 h3 t h0 h10 h1)
  have h13 : p 2 6 := Classical.byContradiction (fun t => c2315 h h10 _x9 h6 t _x18 h1)
  have h14 : p 3 4 := Classical.byContradiction (fun t => c341 h h5 h3 t h10 h11 _x18)
  exact c1558 h _x4 h2 h13 _x26 h12 h14
theorem c5631 (_x3 : ¬ p 0 3) (_x15 : ¬ p 2 4) (_x6 : p 0 6) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x9 : ¬ p 1 3) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 _x11 t _x25)
  have h1 : p 2 6 := Classical.byContradiction (fun t => c1785 h _x7 _x3 _x21 t _x15 _x25)
  exact c1928 h _x6 _x4 h0 _x27 _x18 h1
theorem c5632 (_x10 : ¬ p 1 4) (_x21 : ¬ p 3 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 0 6 := Classical.byContradiction (fun t => c1361 h _x7 t _x21 _x9 _x10 h2)
  have h4 : ¬ p 2 4 := fun t => c1924 h h3 _x4 t h0 _x27 _x26
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5631 h t h4 h3 _x21 _x7 h0 _x4 h1 _x9 h2 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 2 3 := fun t => c1852 h h3 h5 t h0 _x27 _x26
  exact c301 h _x7 h6 h7 _x9 _x10 h2
theorem c5633 (_x6 : p 0 6) (_x20 : ¬ p 3 5) (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 1 7 := fun t => c1468 h _x6 _x4 _x10 t _x27 _x26
  have h2 : ¬ p 2 3 := fun t => c1852 h _x6 _x3 t _x18 _x27 _x26
  exact c2273 h h1 _x11 _x20 h2 _x15 h0
theorem c5634 (_x3 : p 0 3) (_x21 : ¬ p 3 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c5632 h t _x21 _x7 _x4 _x9 _x26 _x27)
  have h2 : ¬ p 2 4 := fun t => c2452 h _x12 h1 t h0 _x27 _x26
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : ¬ p 3 5 := fun t => c1132 h _x4 _x3 t _x26 _x12 h1
  have h7 : ¬ p 0 6 := fun t => c5633 h t h6 _x3 h2 h1 h0 _x4 h3 _x26 _x27
  have h8 : p 2 5 := Classical.byContradiction (fun t => c429 h h7 h5 t h3 _x9 _x21)
  have h9 : p 3 7 := Classical.byContradiction (fun t => c1759 h h7 h5 h2 h4 t _x21)
  have h10 : p 4 5 := Classical.byContradiction (fun t => c2031 h _x7 h7 _x21 h6 t h4)
  exact c1712 h _x4 _x3 h9 h0 h8 h10
theorem c5635 (_x21 : ¬ p 3 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 1 4 := Classical.byContradiction (fun t => c5632 h t _x21 _x7 _x4 _x9 _x26 _x27)
  have h4 : ¬ p 2 4 := fun t => c2452 h _x12 h3 t h0 _x27 _x26
  have h5 : ¬ p 0 3 := fun t => c5634 h t _x21 _x12 _x7 _x4 _x9 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 h5 _x9 h1 t h2)
  have h7 : p 2 6 := Classical.byContradiction (fun t => c1785 h _x7 h5 _x21 t h4 h2)
  exact c2456 h _x12 h3 h6 _x27 h0 h7
theorem c5636 (_x3 : ¬ p 0 3) (_x10 : p 1 4) (_x21 : p 3 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 2 4 := fun t => c2452 h _x12 _x10 t _x18 _x27 _x26
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 h1 t h2)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c325 h _x7 _x3 _x9 t h0 h2)
  have h5 : ¬ p 2 3 := fun t => c2052 h _x10 h4 t _x21 _x26 h3
  have h6 : ¬ p 2 6 := fun t => c2456 h _x12 _x10 h3 _x27 _x18 t
  have h7 : ¬ p 4 6 := fun t => c2448 h _x10 h4 _x18 _x27 _x26 t
  exact c1777 h _x7 _x3 h5 h6 h7 h2
theorem c5637 (_x23 : p 4 5) (_x20 : ¬ p 3 5) (_x3 : p 0 3) (_x15 : ¬ p 2 4) (_x10 : p 1 4) (_x21 : p 3 6) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x25 : ¬ p 4 7) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 0 5 := fun t => c1134 h t _x3 _x21 _x12 _x10 _x23
  have h1 : ¬ p 2 3 := fun t => c1692 h _x4 _x3 t _x18 _x27 _x23
  exact c1745 h _x7 h0 _x20 h1 _x15 _x25
theorem c5638 (_x10 : p 1 4) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 3 6 := Classical.byContradiction (fun t => c5635 h t _x12 _x7 _x4 _x9 _x26 _x27)
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : ¬ p 2 4 := fun t => c2452 h _x12 _x10 t h1 _x27 _x26
  have h5 : p 0 3 := Classical.byContradiction (fun t => c5636 h t _x10 h0 _x12 _x7 h1 _x9 _x26 _x27)
  have h6 : ¬ p 0 2 := fun t => c5541 h h5 t
  have h7 : ¬ p 3 5 := fun t => c1132 h _x4 h5 t _x26 _x12 _x10
  have h8 : ¬ p 4 5 := fun t => c5637 h t h7 h5 h4 _x10 h0 _x12 _x7 h1 _x4 h3 _x27
  have h9 : p 1 7 := Classical.byContradiction (fun t => c857 h _x7 h6 h4 h8 h2 t)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c1637 h _x7 h6 t h7 h8 h3)
  exact c340 h _x4 h5 h10 h1 h9 _x10
theorem c5639 (_x3 : p 0 3) (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 4 := fun t => c5638 h t _x12 _x7 _x4 _x9 _x26 _x27
  have h1 : p 3 6 := Classical.byContradiction (fun t => c5635 h t _x12 _x7 _x4 _x9 _x26 _x27)
  have h2 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h3 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h4 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h5 : ¬ p 0 2 := fun t => c5541 h _x3 t
  have h6 : p 2 5 := Classical.byContradiction (fun t => c861 h _x7 h5 t h3 h0 h4)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c301 h _x7 h5 t _x9 h0 h4)
  have h8 : ¬ p 4 6 := fun t => c1568 h _x4 _x3 h7 h6 _x26 t
  have h9 : ¬ p 0 6 := fun t => c1852 h t _x3 h7 h2 _x27 _x26
  have h10 : ¬ p 4 5 := fun t => c1692 h _x4 _x3 h7 h2 _x27 t
  have h11 : ¬ p 1 7 := fun t => c2418 h t _x12 h1 h7 h6 _x27
  exact c1507 h _x7 h9 h8 h10 h3 h11
theorem c5640 (_x12 : p 1 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h1 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h2 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h3 : p 3 6 := Classical.byContradiction (fun t => c5635 h t _x12 _x7 _x4 _x9 _x26 _x27)
  have h4 : ¬ p 1 4 := fun t => c5638 h t _x12 _x7 _x4 _x9 _x26 _x27
  have h5 : ¬ p 0 3 := fun t => c5639 h t _x12 _x7 _x4 _x9 _x26 _x27
  have h6 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 h5 _x9 h1 t h2)
  have h7 : p 3 5 := Classical.byContradiction (fun t => c1245 h _x7 h5 t h1 h4 h2)
  have h8 : ¬ p 1 2 := fun t => c2374 h _x12 t h0 _x27 h7 h3
  have h9 : p 2 4 := Classical.byContradiction (fun t => c325 h _x7 h5 _x9 h8 t h2)
  have h10 : p 2 3 := Classical.byContradiction (fun t => c333 h _x7 h5 t h8 h4 h2)
  have h11 : ¬ p 1 7 := fun t => c2496 h t _x12 _x26 h6 h9 h0
  have h12 : ¬ p 0 6 := fun t => c1924 h t _x4 h9 h0 _x27 _x26
  have h13 : ¬ p 4 6 := fun t => c2602 h h0 h9 t h3 h7 _x27
  have h14 : ¬ p 0 2 := fun t => c1524 h _x4 t h10 h3 _x26 h6
  exact c939 h h12 h14 h8 h11 h2 h13
theorem c5641 (_x3 : ¬ p 0 3) (_x10 : ¬ p 1 4) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 4 5 := Classical.byContradiction (fun t => c1229 h _x7 _x3 _x9 h2 t h3)
  have h5 : p 4 6 := Classical.byContradiction (fun t => c1321 h _x7 _x3 _x9 h0 t h3)
  have h6 : ¬ p 0 2 := fun t => c1920 h _x4 t h1 _x27 _x26 h5
  have h7 : ¬ p 2 3 := fun t => c2578 h h1 t _x21 h5 h4 _x27
  exact c301 h _x7 h6 h7 _x9 _x10 h3
theorem c5642 (_x10 : ¬ p 1 4) (_x21 : p 3 6) (_x7 : ¬ p 0 7) (_x4 : p 0 4) (_x9 : ¬ p 1 3) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 1 6 := fun t => c5640 h t _x7 _x4 _x9 _x26 _x27
  have h1 : p 2 7 := Classical.byContradiction (fun t => c5630 h t _x4 _x9 _x26 _x27)
  have h2 : ¬ p 1 5 := fun t => c3592 h t _x9 _x26 _x27
  have h3 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h4 : p 0 3 := Classical.byContradiction (fun t => c5641 h t _x10 _x21 _x7 _x4 _x9 _x26 _x27)
  have h5 : ¬ p 0 2 := fun t => c5541 h h4 t
  have h6 : p 2 5 := Classical.byContradiction (fun t => c861 h _x7 h5 t h2 _x10 h3)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c301 h _x7 h5 t _x9 _x10 h3)
  have h8 : p 2 6 := Classical.byContradiction (fun t => c945 h _x7 h5 t h0 _x10 h3)
  have h9 : ¬ p 2 4 := fun t => c1596 h _x4 h4 _x21 _x26 h6 t
  have h10 : ¬ p 4 6 := fun t => c1568 h _x4 h4 h7 h6 _x26 t
  have h11 : ¬ p 0 5 := fun t => c1860 h t h4 _x21 h8 h1 _x27
  exact c739 h h11 h5 h9 h10 h0 h2
theorem c5643 (_x14 : p 2 3) (_x3 : p 0 3) (_x12 : ¬ p 1 6) (_x7 : ¬ p 0 7) (_x18 : p 2 7) (_x4 : p 0 4) (_x11 : ¬ p 1 5) (_x26 : p 5 6) (_x27 : p 5 7) : False := by
  have h0 : ¬ p 4 7 := fun t => c3393 h t _x26 _x27
  have h1 : ¬ p 0 6 := fun t => c1852 h t _x3 _x14 _x18 _x27 _x26
  have h2 : ¬ p 4 5 := fun t => c1692 h _x4 _x3 _x14 _x18 _x27 t
  exact c1503 h _x7 h1 _x12 _x11 h2 h0
end A5.SixCert
