import A5Gap4S03
namespace A5.Gap4
variable {p : P} (h : Bad p)
include h
theorem c765 (_x18 : ¬ p 2 5) (_x15 : ¬ p 2 2) (_x12 : ¬ p 1 5) (_x16 : ¬ p 2 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 0 4 := fun t => c667 h _x18 t _x11 _x12 _x15 _x16
  have h2 : p 3 2 := Classical.byContradiction (fun t => c179 h h1 _x11 _x12 _x18 _x15 t)
  have h3 : p 3 3 := Classical.byContradiction (fun t => c180 h h1 _x11 _x12 _x18 _x16 t)
  exact c78 h h2 h3 h0
theorem c766 (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x14 : p 2 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 2 0 := Classical.byContradiction (fun t => c764 h t _x15 _x17 _x12 _x11)
  have h2 : ¬ p 2 5 := fun t => c44 h h1 _x14 t
  exact c765 h h2 _x15 _x12 h0 _x11
theorem c767 (_x17 : ¬ p 2 4) (_x14 : p 2 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 2 2 := Classical.byContradiction (fun t => c766 h t _x17 _x14 _x12 _x11)
  have h2 : ¬ p 2 5 := fun t => c53 h _x14 h1 t
  have h3 : ¬ p 2 0 := fun t => c41 h t _x14 h1
  have h4 : p 0 0 := Classical.byContradiction (fun t => c650 h t h2 h3 _x11 _x12)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c662 h t h2 _x12 _x11 h0)
  have h6 : ¬ p 0 2 := fun t => c5 h h4 t h5
  have h7 : ¬ p 0 1 := fun t => c2 h h4 t h5
  have h8 : ¬ p 0 5 := fun t => c9 h h4 h5 t
  have h9 : p 1 2 := Classical.byContradiction (fun t => c638 h h6 t h2 _x12 _x17)
  have h10 : p 1 1 := Classical.byContradiction (fun t => c634 h h2 h7 _x12 t _x17)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c666 h h8 h2 h0 _x11 t)
  exact c31 h h10 h9 h11
theorem c768 (_x14 : p 2 1) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 2 4 := Classical.byContradiction (fun t => c767 h t _x14 _x12 _x11)
  have h2 : ¬ p 2 5 := fun t => c56 h _x14 h1 t
  have h3 : ¬ p 2 2 := fun t => c52 h _x14 t h1
  exact c765 h h2 h3 _x12 h0 _x11
theorem c769 (_x3 : p 0 2) (_x1 : p 0 0) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : ¬ p 0 3 := fun t => c5 h _x1 _x3 t
  have h2 : ¬ p 0 1 := fun t => c1 h _x1 t _x3
  have h3 : p 1 1 := Classical.byContradiction (fun t => c660 h h1 _x11 _x14 h0 t)
  have h4 : p 1 2 := Classical.byContradiction (fun t => c661 h h1 t h0 _x15 _x11)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c653 h h2 _x11 _x14 h0 t)
  exact c31 h h3 h4 h5
theorem c770 (_x3 : ¬ p 0 2) (_x7 : p 1 0) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 1 1 := Classical.byContradiction (fun t => c656 h _x3 _x11 _x15 _x14 t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c657 h _x3 _x11 t _x15 h0)
  exact c22 h _x7 h1 h2
theorem c771 (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) (_x16 : ¬ p 2 3) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c682 h _x13 t _x14 _x11 _x16 _x15)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c770 h t h0 _x15 _x14 _x11)
  have h2 : ¬ p 0 0 := fun t => c769 h h1 t _x15 _x14 _x11
  have h3 : p 1 1 := Classical.byContradiction (fun t => c647 h h2 _x11 t _x13 _x14)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c649 h h2 _x11 t _x13 _x16)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c648 h h2 _x11 _x15 t _x13)
  exact c31 h h3 h5 h4
theorem c772 (_x8 : p 1 1) (_x10 : p 1 3) (_x1 : ¬ p 0 0) (_x17 : ¬ p 2 4) (_x15 : ¬ p 2 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c31 h _x8 t _x10
  have h1 : ¬ p 1 0 := fun t => c22 h t _x8 _x10
  exact c628 h _x1 h0 h1 _x15 _x17
theorem c773 (_x8 : ¬ p 1 1) (_x3 : p 0 2) (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 0 5 := Classical.byContradiction (fun t => c644 h t _x12 _x8 h0 _x17)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c660 h t _x11 h0 h1 _x8)
  exact c18 h _x3 h3 h2
theorem c774 (_x3 : p 0 2) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 2 5 := Classical.byContradiction (fun t => c765 h t _x15 _x12 h0 _x11)
  have h2 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h3 : p 2 0 := Classical.byContradiction (fun t => c771 h t _x15 h2 _x11 h0)
  have h4 : ¬ p 2 4 := fun t => c50 h h3 t h1
  have h5 : p 1 1 := Classical.byContradiction (fun t => c773 h t _x3 h4 _x12 _x11)
  have h6 : ¬ p 1 3 := fun t => c772 h h5 t _x1 h4 _x15
  have h7 : p 0 1 := Classical.byContradiction (fun t => c653 h t _x11 h2 h0 h6)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c646 h t _x12 h4 h0 h6)
  exact c13 h h7 _x3 h8
theorem c775 (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 2 5 := Classical.byContradiction (fun t => c765 h t _x15 _x12 h0 _x11)
  have h2 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h3 : p 2 0 := Classical.byContradiction (fun t => c771 h t _x15 h2 _x11 h0)
  have h4 : ¬ p 2 4 := fun t => c50 h h3 t h1
  have h5 : ¬ p 0 2 := fun t => c774 h t _x1 _x15 _x12 _x11
  have h6 : p 1 1 := Classical.byContradiction (fun t => c656 h h5 _x11 _x15 h2 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c657 h h5 _x11 t _x15 h0)
  exact c772 h h6 h7 _x1 h4 _x15
theorem c776 (_x15 : ¬ p 2 2) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 2 5 := Classical.byContradiction (fun t => c765 h t _x15 _x12 h1 _x11)
  have h3 : p 2 0 := Classical.byContradiction (fun t => c771 h t _x15 h0 _x11 h1)
  have h4 : ¬ p 2 4 := fun t => c50 h h3 t h2
  have h5 : p 0 0 := Classical.byContradiction (fun t => c775 h t _x15 _x12 _x11)
  have h6 : ¬ p 0 2 := fun t => c769 h t h5 _x15 h0 _x11
  have h7 : p 1 1 := Classical.byContradiction (fun t => c656 h h6 _x11 _x15 h0 t)
  have h8 : p 1 3 := Classical.byContradiction (fun t => c657 h h6 _x11 t _x15 h1)
  have h9 : ¬ p 1 0 := fun t => c770 h h6 t _x15 h0 _x11
  have h10 : ¬ p 1 2 := fun t => c31 h h7 t h8
  have h11 : p 3 0 := Classical.byContradiction (fun t => c253 h h6 _x15 h4 _x11 h9 t)
  have h12 : p 3 3 := Classical.byContradiction (fun t => c135 h h6 h10 _x11 h4 h1 t)
  have h13 : p 3 1 := Classical.byContradiction (fun t => c134 h h6 h10 _x11 h4 h0 t)
  exact c62 h h11 h13 h12
theorem c777 (_x3 : ¬ p 0 2) (_x17 : ¬ p 2 4) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x15 : p 2 2) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c638 h _x3 _x9 t _x12 _x17)
  have h1 : p 2 0 := Classical.byContradiction (fun t => c635 h _x3 _x9 _x17 t _x7)
  exact c47 h h1 _x15 h0
theorem c779 (_x18 : ¬ p 2 5) (_x1 : p 0 0) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 0 1 := Classical.byContradiction (fun t => c654 h _x18 t h0 _x11 _x12)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c662 h t _x18 _x12 _x11 h1)
  exact c2 h _x1 h2 h3
theorem c780 (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x1 : p 0 0) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c760 h t _x11
  have h1 : p 0 1 := Classical.byContradiction (fun t => c651 h _x11 t _x13 _x14 _x7)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c659 h t _x11 h0 _x13 _x7)
  exact c2 h _x1 h1 h2
theorem c781 (_x1 : p 0 0) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c776 h t _x12 _x11)
  have h1 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h2 : ¬ p 2 3 := fun t => c760 h t _x11
  have h3 : p 2 5 := Classical.byContradiction (fun t => c779 h t _x1 _x12 _x11)
  have h4 : ¬ p 2 0 := fun t => c47 h t h0 h3
  have h5 : ¬ p 2 4 := fun t => c59 h h0 t h3
  have h6 : p 1 0 := Classical.byContradiction (fun t => c780 h t h4 _x1 h1 _x11)
  have h7 : ¬ p 1 3 := fun t => c696 h h6 t h5 h2 h4 h1
  have h8 : p 1 1 := Classical.byContradiction (fun t => c467 h h6 h4 h2 h1 t h5)
  have h9 : ¬ p 1 2 := fun t => c21 h h6 h8 t
  have h10 : p 0 1 := Classical.byContradiction (fun t => c653 h t _x11 h1 h2 h7)
  have h11 : p 0 2 := Classical.byContradiction (fun t => c637 h t h9 h7 h2 h5)
  exact c1 h _x1 h10 h11
theorem c782 (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 0 0 := fun t => c781 h t _x12 _x11
  have h2 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h3 : ¬ p 2 3 := fun t => c760 h t _x11
  have h4 : p 1 1 := Classical.byContradiction (fun t => c647 h h1 _x11 t _x13 h2)
  have h5 : p 1 3 := Classical.byContradiction (fun t => c649 h h1 _x11 t _x13 h3)
  have h6 : ¬ p 1 2 := fun t => c31 h h4 t h5
  have h7 : ¬ p 1 0 := fun t => c22 h t h4 h5
  have h8 : p 3 2 := Classical.byContradiction (fun t => c214 h h1 _x13 _x17 _x11 h6 t)
  have h9 : p 3 1 := Classical.byContradiction (fun t => c93 h h1 h7 _x11 _x17 h2 t)
  exact c73 h h9 h8 h0
theorem c783 (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c776 h t _x12 _x11)
  have h1 : ¬ p 2 1 := fun t => c768 h t _x12 _x11
  have h2 : ¬ p 2 3 := fun t => c760 h t _x11
  have h3 : p 2 0 := Classical.byContradiction (fun t => c782 h t _x17 _x12 _x11)
  have h4 : ¬ p 2 5 := fun t => c47 h h3 h0 t
  have h5 : p 0 1 := Classical.byContradiction (fun t => c654 h h4 t h1 _x11 _x12)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c662 h t h4 _x12 _x11 h2)
  have h7 : ¬ p 0 2 := fun t => c11 h h5 t h6
  have h8 : ¬ p 0 5 := fun t => c15 h h5 h6 t
  have h9 : p 1 2 := Classical.byContradiction (fun t => c638 h h7 t h4 _x12 _x17)
  have h10 : p 1 1 := Classical.byContradiction (fun t => c664 h h8 h4 _x11 t h1)
  have h11 : p 1 3 := Classical.byContradiction (fun t => c666 h h8 h4 h2 _x11 t)
  exact c31 h h10 h9 h11
theorem c784 (_x12 : ¬ p 1 5) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c776 h t _x12 _x11)
  have h1 : ¬ p 0 0 := fun t => c781 h t _x12 _x11
  have h2 : p 2 4 := Classical.byContradiction (fun t => c783 h t _x12 _x11)
  have h3 : ¬ p 2 5 := fun t => c59 h h0 h2 t
  have h4 : ¬ p 2 0 := fun t => c46 h t h0 h2
  exact c650 h h1 h3 h4 _x11 _x12
theorem c785 (_x1 : ¬ p 0 0) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 1 1 := Classical.byContradiction (fun t => c647 h _x1 _x11 t _x13 _x14)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c649 h _x1 _x11 t _x13 h1)
  exact c35 h h2 h3 h0
theorem c786 (_x17 : p 2 4) (_x15 : p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : ¬ p 2 1 := fun t => c52 h t _x15 _x17
  have h3 : ¬ p 2 5 := fun t => c59 h _x15 _x17 t
  have h4 : ¬ p 2 0 := fun t => c46 h t _x15 _x17
  have h5 : p 0 0 := Classical.byContradiction (fun t => c785 h t h4 h2 _x11)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c780 h t h4 h5 h2 _x11)
  have h7 : ¬ p 1 3 := fun t => c29 h h6 t h0
  have h8 : p 0 5 := Classical.byContradiction (fun t => c666 h t h3 h1 _x11 h7)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c653 h t _x11 h2 h1 h7)
  exact c4 h h5 h9 h8
theorem c787 (_x14 : ¬ p 2 1) (_x1 : p 0 0) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 1 0 := Classical.byContradiction (fun t => c780 h t _x13 _x1 _x14 _x11)
  have h3 : ¬ p 1 1 := fun t => c24 h h2 t h0
  exact c467 h h2 _x13 h1 _x14 h3 _x17
theorem c788 (_x7 : p 1 0) (_x18 : ¬ p 2 5) (_x1 : p 0 0) (_x17 : ¬ p 2 4) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : ¬ p 1 3 := fun t => c29 h _x7 t h0
  have h3 : ¬ p 1 1 := fun t => c24 h _x7 t h0
  have h4 : p 0 5 := Classical.byContradiction (fun t => c666 h t _x18 h1 _x11 h2)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c633 h t _x17 h2 h3 h1)
  exact c4 h _x1 h5 h4
theorem c789 (_x1 : p 0 0) (_x13 : ¬ p 2 0) (_x15 : p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c786 h t _x15 _x11
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 2 1 := Classical.byContradiction (fun t => c787 h t _x1 _x13 h0 _x11)
  have h3 : ¬ p 2 5 := fun t => c53 h h2 _x15 t
  have h4 : ¬ p 1 0 := fun t => c788 h t h3 _x1 h0 _x11
  have h5 : p 0 3 := Classical.byContradiction (fun t => c659 h t _x11 h1 _x13 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c663 h t _x11 h3 _x13 h4)
  exact c9 h _x1 h5 h6
theorem c790 (_x13 : ¬ p 2 0) (_x15 : p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 2 4 := fun t => c786 h t _x15 _x11
  have h2 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h3 : ¬ p 2 3 := fun t => c760 h t _x11
  have h4 : ¬ p 0 0 := fun t => c789 h t _x13 _x15 _x11
  have h5 : p 1 3 := Classical.byContradiction (fun t => c649 h h4 _x11 t _x13 h3)
  have h6 : ¬ p 1 2 := fun t => c38 h t h5 h2
  have h7 : ¬ p 1 1 := fun t => c35 h t h5 h2
  have h8 : p 3 2 := Classical.byContradiction (fun t => c214 h h4 _x13 h1 _x11 h6 t)
  have h9 : p 3 1 := Classical.byContradiction (fun t => c213 h h4 _x13 h1 _x11 h7 t)
  exact c73 h h9 h8 h0
theorem c791 (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c790 h t _x15 _x11)
  have h1 : ¬ p 2 1 := fun t => c41 h h0 t _x15
  have h2 : ¬ p 2 5 := fun t => c47 h h0 _x15 t
  have h3 : ¬ p 2 4 := fun t => c786 h t _x15 _x11
  have h4 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h5 : ¬ p 2 3 := fun t => c760 h t _x11
  have h6 : p 0 5 := Classical.byContradiction (fun t => c664 h t h2 _x11 _x8 h1)
  have h7 : p 1 0 := Classical.byContradiction (fun t => c627 h _x1 h3 t h1 _x8)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c660 h t _x11 h1 h5 _x8)
  have h9 : ¬ p 1 3 := fun t => c29 h h7 t h4
  have h10 : ¬ p 0 1 := fun t => c15 h t h8 h6
  exact c653 h h10 _x11 h1 h5 h9
theorem c792 (_x1 : ¬ p 0 0) (_x15 : p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 4 := fun t => c786 h t _x15 _x11
  have h1 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h2 : ¬ p 2 3 := fun t => c760 h t _x11
  have h3 : p 1 1 := Classical.byContradiction (fun t => c791 h t _x1 _x15 _x11)
  have h4 : ¬ p 1 3 := fun t => c35 h h3 t h1
  have h5 : ¬ p 1 0 := fun t => c24 h t h3 h1
  exact c629 h _x1 h0 h4 h5 h2
theorem c793 (_x10 : ¬ p 1 3) (_x15 : p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c792 h t _x15 _x11)
  have h1 : p 2 0 := Classical.byContradiction (fun t => c790 h t _x15 _x11)
  have h2 : ¬ p 2 1 := fun t => c41 h h1 t _x15
  have h3 : ¬ p 2 5 := fun t => c47 h h1 _x15 t
  have h4 : ¬ p 2 3 := fun t => c760 h t _x11
  have h5 : p 0 5 := Classical.byContradiction (fun t => c666 h t h3 h4 _x11 _x10)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c653 h t _x11 h2 h4 _x10)
  exact c4 h h0 h6 h5
theorem c794 (_x15 : p 2 2) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h1 : ¬ p 2 4 := fun t => c786 h t _x15 _x11
  have h2 : p 2 0 := Classical.byContradiction (fun t => c790 h t _x15 _x11)
  have h3 : ¬ p 2 5 := fun t => c47 h h2 _x15 t
  have h4 : ¬ p 2 1 := fun t => c41 h h2 t _x15
  have h5 : p 0 0 := Classical.byContradiction (fun t => c792 h t _x15 _x11)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c793 h t _x15 _x11)
  have h7 : ¬ p 1 2 := fun t => c38 h t h6 h0
  have h8 : ¬ p 1 1 := fun t => c35 h t h6 h0
  have h9 : p 0 2 := Classical.byContradiction (fun t => c636 h t h7 h4 h1 h8)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c664 h t h3 _x11 h8 h4)
  exact c7 h h5 h9 h10
theorem c795 (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x1 : p 0 0) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 2 := fun t => c794 h t _x11
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 0 3 := Classical.byContradiction (fun t => c661 h t _x9 h1 h0 _x11)
  have h3 : ¬ p 0 2 := fun t => c5 h _x1 t h2
  have h4 : ¬ p 0 1 := fun t => c2 h _x1 t h2
  have h5 : ¬ p 0 5 := fun t => c9 h _x1 h2 t
  have h6 : p 2 1 := Classical.byContradiction (fun t => c656 h h3 _x11 h0 t _x8)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c632 h h4 _x9 h0 _x8 t)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c665 h h5 _x9 t h0 _x11)
  exact c56 h h6 h7 h8
theorem c796 (_x8 : ¬ p 1 1) (_x1 : p 0 0) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 2 := fun t => c794 h t _x11
  have h1 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h2 : ¬ p 2 3 := fun t => c760 h t _x11
  have h3 : p 1 2 := Classical.byContradiction (fun t => c795 h t _x8 _x1 _x11)
  have h4 : ¬ p 1 3 := fun t => c38 h h3 t h1
  have h5 : p 0 2 := Classical.byContradiction (fun t => c657 h t _x11 h4 h0 h2)
  have h6 : ¬ p 2 5 := fun t => c611 h _x11 h2 _x8 h4 h0 t
  have h7 : ¬ p 0 5 := fun t => c7 h _x1 h5 t
  exact c666 h h7 h6 h2 _x11 h4
theorem c797 (_x1 : p 0 0) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 2 2 := fun t => c794 h t _x11
  have h1 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h2 : ¬ p 2 3 := fun t => c760 h t _x11
  have h3 : p 1 1 := Classical.byContradiction (fun t => c796 h t _x1 _x11)
  have h4 : ¬ p 1 3 := fun t => c35 h h3 t h1
  have h5 : ¬ p 1 2 := fun t => c33 h h3 t h1
  have h6 : p 0 2 := Classical.byContradiction (fun t => c657 h t _x11 h4 h0 h2)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c661 h t h5 h2 h0 _x11)
  exact c5 h _x1 h6 h7
theorem c798 (_x8 : p 1 1) (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 0 0 := fun t => c797 h t _x11
  have h2 : ¬ p 2 2 := fun t => c794 h t _x11
  have h3 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h4 : ¬ p 2 3 := fun t => c760 h t _x11
  have h5 : ¬ p 1 3 := fun t => c35 h _x8 t h3
  have h6 : ¬ p 1 0 := fun t => c24 h t _x8 h3
  have h7 : ¬ p 1 2 := fun t => c33 h _x8 t h3
  have h8 : p 3 2 := Classical.byContradiction (fun t => c90 h h1 h6 h5 h4 h2 t)
  have h9 : p 3 3 := Classical.byContradiction (fun t => c86 h h1 h6 h7 h2 h4 t)
  exact c78 h h8 h9 h0
theorem c799 (_x10 : ¬ p 1 3) (_x11 : ¬ p 1 4) : False := by
  have h0 : ¬ p 1 1 := fun t => c798 h t _x11
  have h1 : ¬ p 0 0 := fun t => c797 h t _x11
  have h2 : ¬ p 2 2 := fun t => c794 h t _x11
  have h3 : ¬ p 2 3 := fun t => c760 h t _x11
  have h4 : p 2 0 := Classical.byContradiction (fun t => c649 h h1 _x11 _x10 t h3)
  have h5 : p 0 2 := Classical.byContradiction (fun t => c657 h t _x11 _x10 h2 h3)
  have h6 : ¬ p 2 5 := fun t => c611 h _x11 h3 h0 _x10 h2 t
  have h7 : p 0 5 := Classical.byContradiction (fun t => c666 h t h6 h3 _x11 _x10)
  have h8 : ¬ p 0 3 := fun t => c18 h h5 t h7
  have h9 : ¬ p 0 1 := fun t => c13 h t h5 h7
  have h10 : p 2 1 := Classical.byContradiction (fun t => c660 h h8 _x11 t h3 h0)
  have h11 : p 2 4 := Classical.byContradiction (fun t => c633 h h9 t _x10 h0 h3)
  exact c43 h h4 h10 h11
theorem c800 (_x11 : ¬ p 1 4) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 2 3 := fun t => c760 h t _x11
  have h2 : p 1 5 := Classical.byContradiction (fun t => c784 h t _x11)
  have h3 : ¬ p 2 2 := fun t => c794 h t _x11
  have h4 : ¬ p 0 0 := fun t => c797 h t _x11
  have h5 : p 1 3 := Classical.byContradiction (fun t => c799 h t _x11)
  have h6 : ¬ p 1 2 := fun t => c38 h t h5 h2
  have h7 : ¬ p 1 0 := fun t => c29 h t h5 h2
  have h8 : p 2 0 := Classical.byContradiction (fun t => c648 h h4 _x11 h3 h6 t)
  have h9 : p 2 4 := Classical.byContradiction (fun t => c628 h h4 h6 h7 h3 t)
  have h10 : p 3 3 := Classical.byContradiction (fun t => c86 h h4 h7 h6 h3 h1 t)
  have h11 : ¬ p 2 1 := fun t => c43 h h8 t h9
  have h12 : ¬ p 3 1 := fun t => c75 h t h10 h0
  exact c85 h h4 h7 h6 h3 h11 h12
theorem c801 (_x21 : ¬ p 3 2) (_x10 : p 1 3) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : ¬ p 1 2 := fun t => c37 h t _x10 h0
  have h2 : ¬ p 1 0 := fun t => c28 h t _x10 h0
  have h3 : p 2 4 := Classical.byContradiction (fun t => c628 h _x1 h1 h2 _x15 t)
  have h4 : ¬ p 1 5 := fun t => c40 h _x10 h0 t
  have h5 : p 2 1 := Classical.byContradiction (fun t => c81 h _x1 h2 _x8 t _x15 _x21)
  have h6 : p 2 5 := Classical.byContradiction (fun t => c98 h _x1 h2 h4 t _x15 _x21)
  exact c56 h h5 h3 h6
theorem c802 (_x10 : p 1 3) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : ¬ p 1 2 := fun t => c37 h t _x10 h0
  have h3 : ¬ p 1 0 := fun t => c28 h t _x10 h0
  have h4 : p 3 2 := Classical.byContradiction (fun t => c801 h t _x10 _x8 _x1 _x15)
  have h5 : ¬ p 3 1 := fun t => c73 h t h4 h1
  have h6 : ¬ p 3 3 := fun t => c78 h h4 t h1
  have h7 : p 2 1 := Classical.byContradiction (fun t => c85 h _x1 h3 h2 _x15 t h5)
  have h8 : p 2 0 := Classical.byContradiction (fun t => c205 h _x1 t _x15 h2 _x8 h5)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c86 h _x1 h3 h2 _x15 t h6)
  exact c42 h h8 h7 h9
theorem c803 (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x7 : ¬ p 1 0) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c628 h _x1 t _x7 _x15 _x17)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c630 h _x1 _x18 _x17 _x7 t)
  exact c39 h h1 h0 h2
theorem c804 (_x7 : ¬ p 1 0) (_x14 : p 2 1) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 1 3 := fun t => c802 h t _x8 _x1 _x15
  have h2 : ¬ p 2 5 := fun t => c622 h _x8 _x7 h1 _x15 t
  have h3 : p 2 4 := Classical.byContradiction (fun t => c803 h t h2 _x7 _x1 _x15)
  have h4 : ¬ p 2 3 := fun t => c54 h _x14 t h3
  have h5 : ¬ p 2 0 := fun t => c43 h t _x14 h3
  have h6 : p 3 1 := Classical.byContradiction (fun t => c209 h _x1 h5 h4 h1 _x8 t)
  have h7 : p 3 2 := Classical.byContradiction (fun t => c90 h _x1 _x7 h1 h4 _x15 t)
  exact c73 h h6 h7 h0
theorem c805 (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 1 3 := fun t => c802 h t _x8 _x1 _x15
  have h2 : p 3 1 := Classical.byContradiction (fun t => c205 h _x1 _x13 _x15 _x9 _x8 t)
  have h3 : p 3 2 := Classical.byContradiction (fun t => c210 h _x1 _x13 _x16 h1 _x9 t)
  exact c73 h h2 h3 h0
theorem c806 (_x16 : ¬ p 2 3) (_x14 : p 2 1) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 1 0 := Classical.byContradiction (fun t => c804 h t _x14 _x8 _x1 _x15)
  have h2 : ¬ p 1 2 := fun t => c26 h h1 t h0
  have h3 : ¬ p 1 5 := fun t => c30 h h1 h0 t
  have h4 : ¬ p 1 3 := fun t => c802 h t _x8 _x1 _x15
  have h5 : p 2 0 := Classical.byContradiction (fun t => c805 h t _x16 h2 _x8 _x1 _x15)
  have h6 : ¬ p 2 4 := fun t => c43 h h5 _x14 t
  have h7 : p 0 1 := Classical.byContradiction (fun t => c633 h t h6 h4 _x8 _x16)
  have h8 : p 0 5 := Classical.byContradiction (fun t => c646 h t h3 h6 _x16 h4)
  have h9 : ¬ p 0 2 := fun t => c13 h h7 t h8
  have h10 : ¬ p 2 5 := fun t => c44 h h5 _x14 t
  exact c638 h h9 h2 h10 h3 h6
theorem c807 (_x14 : p 2 1) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : ¬ p 1 3 := fun t => c802 h t _x8 _x1 _x15
  have h2 : p 1 0 := Classical.byContradiction (fun t => c804 h t _x14 _x8 _x1 _x15)
  have h3 : ¬ p 1 5 := fun t => c30 h h2 h0 t
  have h4 : ¬ p 1 2 := fun t => c26 h h2 t h0
  have h5 : p 2 3 := Classical.byContradiction (fun t => c806 h t _x14 _x8 _x1 _x15)
  have h6 : ¬ p 2 4 := fun t => c54 h _x14 h5 t
  have h7 : ¬ p 2 5 := fun t => c55 h _x14 h5 t
  have h8 : p 0 1 := Classical.byContradiction (fun t => c634 h h7 t h3 _x8 h6)
  have h9 : p 0 3 := Classical.byContradiction (fun t => c641 h h4 t h1 h6 _x15)
  have h10 : p 0 5 := Classical.byContradiction (fun t => c645 h t h3 h6 _x15 h4)
  exact c15 h h8 h9 h10
theorem c808 (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 1 0 := Classical.byContradiction (fun t => c627 h _x1 _x17 t _x14 _x8)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c640 h t _x17 _x10 _x14 _x8)
  have h3 : ¬ p 1 5 := fun t => c30 h h1 h0 t
  have h4 : ¬ p 1 2 := fun t => c26 h h1 t h0
  have h5 : p 0 5 := Classical.byContradiction (fun t => c644 h t h3 _x8 _x14 _x17)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c636 h t h4 _x14 _x17 _x8)
  exact c18 h h6 h2 h5
theorem c809 (_x16 : p 2 3) (_x14 : ¬ p 2 1) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c808 h t _x14 _x10 _x8 _x1)
  have h2 : ¬ p 2 0 := fun t => c48 h t _x16 h1
  have h3 : ¬ p 2 5 := fun t => c60 h _x16 h1 t
  have h4 : p 3 3 := Classical.byContradiction (fun t => c202 h _x1 h2 _x14 _x8 _x10 t)
  have h5 : ¬ p 3 2 := fun t => c78 h t h4 h0
  have h6 : ¬ p 3 0 := fun t => c69 h t h4 h0
  have h7 : ¬ p 3 1 := fun t => c75 h t h4 h0
  exact c672 h h3 h5 h2 h7 h6
theorem c810 (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 2 3 := fun t => c809 h t _x14 _x10 _x8 _x1
  have h2 : p 3 3 := Classical.byContradiction (fun t => c202 h _x1 _x13 _x14 _x8 _x10 t)
  have h3 : p 3 1 := Classical.byContradiction (fun t => c209 h _x1 _x13 h1 _x10 _x8 t)
  exact c75 h h3 h2 h0
theorem c811 (_x20 : p 3 1) (_x18 : ¬ p 2 5) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 3 2 := fun t => c73 h _x20 t h0
  have h2 : ¬ p 3 3 := fun t => c75 h _x20 t h0
  have h3 : p 0 1 := Classical.byContradiction (fun t => c110 h t _x8 _x10 _x16 _x15 h1)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c146 h t _x10 _x8 _x14 _x15 h1)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c307 h t _x18 _x14 _x8 _x10 h2)
  exact c15 h h3 h4 h5
theorem c812 (_x18 : ¬ p 2 5) (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : ¬ p 1 3 := fun t => c802 h t _x8 _x1 _x15
  have h2 : ¬ p 2 1 := fun t => c807 h t _x8 _x1 _x15
  have h3 : ¬ p 2 3 := fun t => c809 h t h2 h1 _x8 _x1
  have h4 : ¬ p 3 1 := fun t => c811 h t _x18 h3 h2 h1 _x8 _x15
  have h5 : p 1 0 := Classical.byContradiction (fun t => c89 h _x1 t h1 h3 h2 h4)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c314 h t _x18 h3 h1 _x8 h4)
  have h7 : p 0 2 := Classical.byContradiction (fun t => c250 h t _x15 h3 h1 _x8 h4)
  have h8 : ¬ p 1 5 := fun t => c30 h h5 h0 t
  have h9 : ¬ p 0 3 := fun t => c18 h h7 t h6
  exact c158 h h9 h1 h8 _x18 h2 h4
theorem c813 (_x8 : ¬ p 1 1) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : ¬ p 1 3 := fun t => c802 h t _x8 _x1 _x15
  have h1 : ¬ p 2 1 := fun t => c807 h t _x8 _x1 _x15
  have h2 : p 2 4 := Classical.byContradiction (fun t => c808 h t h1 h0 _x8 _x1)
  have h3 : p 2 0 := Classical.byContradiction (fun t => c810 h t h1 h0 _x8 _x1)
  have h4 : p 2 5 := Classical.byContradiction (fun t => c812 h t _x8 _x1 _x15)
  exact c50 h h3 h2 h4
theorem c814 (_x21 : ¬ p 3 2) (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 1 1 := Classical.byContradiction (fun t => c813 h t _x1 _x15)
  have h2 : ¬ p 1 0 := fun t => c23 h t h1 h0
  have h3 : ¬ p 1 2 := fun t => c32 h h1 t h0
  have h4 : p 2 4 := Classical.byContradiction (fun t => c628 h _x1 h3 h2 _x15 t)
  have h5 : ¬ p 1 5 := fun t => c36 h h1 h0 t
  have h6 : ¬ p 1 3 := fun t => c34 h h1 t h0
  have h7 : p 2 5 := Classical.byContradiction (fun t => c98 h _x1 h2 h5 t _x15 _x21)
  have h8 : p 2 3 := Classical.byContradiction (fun t => c90 h _x1 h2 h6 t _x15 _x21)
  exact c60 h h8 h4 h7
theorem c815 (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c628 h _x1 _x9 _x7 _x15 t)
  have h2 : p 3 2 := Classical.byContradiction (fun t => c814 h t _x1 _x15)
  have h3 : ¬ p 3 1 := fun t => c73 h t h2 h0
  have h4 : ¬ p 3 3 := fun t => c78 h h2 t h0
  have h5 : p 2 1 := Classical.byContradiction (fun t => c85 h _x1 _x7 _x9 _x15 t h3)
  have h6 : p 2 3 := Classical.byContradiction (fun t => c86 h _x1 _x7 _x9 _x15 t h4)
  exact c54 h h5 h6 h1
theorem c816 (_x1 : ¬ p 0 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 1 1 := Classical.byContradiction (fun t => c813 h t _x1 _x15)
  have h2 : ¬ p 1 0 := fun t => c23 h t h1 h0
  have h3 : ¬ p 1 2 := fun t => c32 h h1 t h0
  exact c815 h h3 h2 _x15 _x1
theorem c817 (_x20 : ¬ p 3 1) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c150 h t _x10 _x9 _x15 _x14 _x20)
  have h2 : p 0 2 := Classical.byContradiction (fun t => c121 h t _x9 _x7 _x13 _x14 _x20)
  exact c5 h h0 h2 h1
theorem c818 (_x16 : p 2 3) (_x17 : p 2 4) (_x8 : p 1 1) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h2 : ¬ p 1 5 := fun t => c36 h _x8 h1 t
  have h3 : ¬ p 1 3 := fun t => c34 h _x8 t h1
  have h4 : ¬ p 2 1 := fun t => c54 h t _x16 _x17
  have h5 : ¬ p 2 0 := fun t => c48 h t _x16 _x17
  have h6 : ¬ p 2 5 := fun t => c60 h _x16 _x17 t
  have h7 : p 3 1 := Classical.byContradiction (fun t => c817 h t h5 h4 h3 _x9 _x7 _x15)
  have h8 : ¬ p 3 2 := fun t => c73 h h7 t h0
  have h9 : ¬ p 3 0 := fun t => c64 h t h7 h0
  exact c438 h _x8 _x7 h2 h1 h6 h5 h9 h8
theorem c820 (_x21 : ¬ p 3 2) (_x16 : ¬ p 2 3) (_x17 : p 2 4) (_x8 : p 1 1) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : ¬ p 1 5 := fun t => c36 h _x8 h0 t
  have h2 : ¬ p 1 3 := fun t => c34 h _x8 t h0
  have h3 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h4 : p 0 5 := Classical.byContradiction (fun t => c195 h t h1 h2 _x16 _x15 _x21)
  have h5 : ¬ p 0 1 := fun t => c4 h h3 t h4
  have h6 : ¬ p 0 3 := fun t => c9 h h3 t h4
  have h7 : p 2 1 := Classical.byContradiction (fun t => c230 h h5 t _x16 h2 _x9 _x21)
  have h8 : p 2 5 := Classical.byContradiction (fun t => c159 h h6 h2 h1 t _x15 _x21)
  exact c56 h h7 _x17 h8
theorem c821 (_x17 : p 2 4) (_x8 : p 1 1) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : ¬ p 1 3 := fun t => c34 h _x8 t h0
  have h3 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h4 : ¬ p 2 3 := fun t => c818 h t _x17 _x8 _x9 _x7 _x15
  have h5 : p 3 2 := Classical.byContradiction (fun t => c820 h t h4 _x17 _x8 _x9 _x15)
  have h6 : ¬ p 3 0 := fun t => c67 h t h5 h1
  have h7 : p 0 3 := Classical.byContradiction (fun t => c269 h t h4 _x15 _x9 _x7 h6)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c249 h t _x15 h4 h2 _x7 h6)
  exact c5 h h3 h8 h7
theorem c822 (_x8 : p 1 1) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h2 : ¬ p 1 3 := fun t => c34 h _x8 t h0
  have h3 : ¬ p 1 5 := fun t => c36 h _x8 h0 t
  have h4 : ¬ p 2 4 := fun t => c821 h t _x8 _x9 _x7 _x15
  have h5 : p 0 3 := Classical.byContradiction (fun t => c641 h _x9 t h2 h4 _x15)
  have h6 : p 0 5 := Classical.byContradiction (fun t => c645 h t h3 h4 _x15 _x9)
  exact c9 h h1 h5 h6
theorem c823 (_x17 : ¬ p 2 4) (_x8 : ¬ p 1 1) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c632 h t _x9 _x15 _x8 _x17)
  have h3 : ¬ p 0 3 := fun t => c2 h h1 h2 t
  have h4 : ¬ p 0 5 := fun t => c4 h h1 h2 t
  have h5 : p 1 3 := Classical.byContradiction (fun t => c641 h _x9 h3 t _x17 _x15)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c645 h h4 t _x17 _x15 _x9)
  exact c40 h h5 h0 h6
theorem c824 (_x16 : ¬ p 2 3) (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x12 : ¬ p 1 5) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : ¬ p 1 1 := fun t => c822 h t _x9 _x7 _x15
  have h1 : p 3 0 := Classical.byContradiction (fun t => c269 h _x4 _x16 _x15 _x9 _x7 t)
  have h2 : p 3 1 := Classical.byContradiction (fun t => c270 h _x4 _x16 _x15 _x9 h0 t)
  have h3 : p 3 3 := Classical.byContradiction (fun t => c191 h _x6 _x12 _x9 _x15 _x16 t)
  exact c62 h h1 h2 h3
theorem c825 (_x6 : ¬ p 0 5) (_x4 : ¬ p 0 3) (_x12 : ¬ p 1 5) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 1 1 := fun t => c822 h t _x9 _x7 _x15
  have h2 : p 2 4 := Classical.byContradiction (fun t => c823 h t h1 _x9 _x15)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c824 h t _x6 _x4 _x12 _x9 _x7 _x15)
  have h4 : ¬ p 2 1 := fun t => c54 h t h3 h2
  have h5 : p 3 1 := Classical.byContradiction (fun t => c190 h _x6 _x12 _x9 _x15 h4 t)
  have h6 : p 3 2 := Classical.byContradiction (fun t => c186 h _x6 _x12 h1 h4 _x15 t)
  exact c73 h h5 h6 h0
theorem c826 (_x16 : p 2 3) (_x2 : ¬ p 0 1) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 1 1 := fun t => c822 h t _x9 _x7 _x15
  have h2 : p 2 4 := Classical.byContradiction (fun t => c823 h t h1 _x9 _x15)
  have h3 : ¬ p 2 1 := fun t => c54 h t _x16 h2
  have h4 : ¬ p 2 0 := fun t => c48 h t _x16 h2
  have h5 : p 3 0 := Classical.byContradiction (fun t => c225 h _x2 h3 _x15 _x9 _x7 t)
  have h6 : p 3 2 := Classical.byContradiction (fun t => c221 h _x2 h3 h4 _x7 _x9 t)
  exact c67 h h5 h6 h0
theorem c827 (_x4 : ¬ p 0 3) (_x12 : ¬ p 1 5) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : ¬ p 1 1 := fun t => c822 h t _x9 _x7 _x15
  have h1 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h2 : p 0 5 := Classical.byContradiction (fun t => c825 h t _x4 _x12 _x9 _x7 _x15)
  have h3 : ¬ p 0 1 := fun t => c4 h h1 t h2
  have h4 : ¬ p 2 3 := fun t => c826 h t h3 _x9 _x7 _x15
  have h5 : p 3 0 := Classical.byContradiction (fun t => c269 h _x4 h4 _x15 _x9 _x7 t)
  have h6 : p 3 1 := Classical.byContradiction (fun t => c270 h _x4 h4 _x15 _x9 h0 t)
  have h7 : p 3 3 := Classical.byContradiction (fun t => c106 h h3 h0 _x9 _x15 h4 t)
  exact c62 h h5 h6 h7
theorem c828 (_x12 : ¬ p 1 5) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : ¬ p 1 1 := fun t => c822 h t _x9 _x7 _x15
  have h2 : p 2 4 := Classical.byContradiction (fun t => c823 h t h1 _x9 _x15)
  have h3 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c827 h t _x12 _x9 _x7 _x15)
  have h5 : ¬ p 0 1 := fun t => c2 h h3 t h4
  have h6 : ¬ p 0 5 := fun t => c9 h h3 h4 t
  have h7 : ¬ p 2 3 := fun t => c826 h t h5 _x9 _x7 _x15
  have h8 : p 3 3 := Classical.byContradiction (fun t => c191 h h6 _x12 _x9 _x15 h7 t)
  have h9 : ¬ p 3 2 := fun t => c78 h t h8 h0
  have h10 : p 2 5 := Classical.byContradiction (fun t => c118 h h5 h1 _x12 t _x15 h9)
  have h11 : p 2 1 := Classical.byContradiction (fun t => c186 h h6 _x12 h1 t _x15 h9)
  exact c56 h h11 h2 h10
theorem c829 (_x6 : ¬ p 0 5) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : ¬ p 1 1 := fun t => c822 h t _x9 _x7 _x15
  have h3 : p 1 5 := Classical.byContradiction (fun t => c828 h t _x9 _x7 _x15)
  have h4 : ¬ p 1 3 := fun t => c40 h t h0 h3
  have h5 : ¬ p 2 5 := fun t => c622 h h2 _x7 h4 _x15 t
  have h6 : p 3 3 := Classical.byContradiction (fun t => c311 h _x6 h5 _x15 _x9 h4 t)
  have h7 : p 3 0 := Classical.byContradiction (fun t => c309 h _x6 h5 _x15 _x9 _x7 t)
  exact c69 h h7 h6 h1
theorem c830 (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h3 : ¬ p 1 1 := fun t => c822 h t _x9 _x7 _x15
  have h4 : p 1 5 := Classical.byContradiction (fun t => c828 h t _x9 _x7 _x15)
  have h5 : ¬ p 1 3 := fun t => c40 h t h0 h4
  have h6 : p 0 5 := Classical.byContradiction (fun t => c829 h t _x9 _x7 _x15)
  have h7 : ¬ p 0 1 := fun t => c4 h h2 t h6
  have h8 : ¬ p 0 2 := fun t => c7 h h2 t h6
  have h9 : ¬ p 2 3 := fun t => c826 h t h7 _x9 _x7 _x15
  have h10 : p 3 1 := Classical.byContradiction (fun t => c250 h h8 _x15 h9 h5 h3 t)
  have h11 : p 3 2 := Classical.byContradiction (fun t => c110 h h7 h3 h5 h9 _x15 t)
  exact c73 h h10 h11 h1
theorem c831 (_x6 : p 0 5) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c830 h t _x7 _x15)
  have h3 : ¬ p 1 1 := fun t => c32 h t h2 h0
  have h4 : ¬ p 1 3 := fun t => c37 h h2 t h0
  have h5 : ¬ p 2 5 := fun t => c622 h h3 _x7 h4 _x15 t
  have h6 : ¬ p 1 5 := fun t => c39 h h2 h0 t
  have h7 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h8 : ¬ p 0 1 := fun t => c4 h h7 t _x6
  have h9 : ¬ p 0 2 := fun t => c7 h h7 t _x6
  have h10 : p 3 2 := Classical.byContradiction (fun t => c118 h h8 h3 h6 h5 _x15 t)
  have h11 : p 3 0 := Classical.byContradiction (fun t => c257 h h9 _x15 h5 h6 _x7 t)
  exact c67 h h11 h10 h1
theorem c832 (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : ¬ p 0 5 := fun t => c831 h t _x7 _x15
  have h3 : p 1 2 := Classical.byContradiction (fun t => c830 h t _x7 _x15)
  have h4 : ¬ p 1 1 := fun t => c32 h t h3 h0
  have h5 : ¬ p 1 3 := fun t => c37 h h3 t h0
  have h6 : ¬ p 2 5 := fun t => c622 h h4 _x7 h5 _x15 t
  have h7 : ¬ p 1 5 := fun t => c39 h h3 h0 t
  have h8 : p 2 4 := Classical.byContradiction (fun t => c634 h h6 _x2 h7 h4 t)
  have h9 : p 3 2 := Classical.byContradiction (fun t => c118 h _x2 h4 h7 h6 _x15 t)
  have h10 : ¬ p 3 0 := fun t => c67 h t h9 h1
  have h11 : p 2 1 := Classical.byContradiction (fun t => c305 h h2 h6 t h4 _x7 h10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c313 h h2 h6 t h5 _x7 h10)
  exact c54 h h11 h12 h8
theorem c833 (_x7 : ¬ p 1 0) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c830 h t _x7 _x15)
  have h4 : ¬ p 1 5 := fun t => c39 h h3 h0 t
  have h5 : ¬ p 1 3 := fun t => c37 h h3 t h0
  have h6 : ¬ p 1 1 := fun t => c32 h t h3 h0
  have h7 : ¬ p 2 5 := fun t => c622 h h6 _x7 h5 _x15 t
  have h8 : p 0 1 := Classical.byContradiction (fun t => c832 h t _x7 _x15)
  have h9 : ¬ p 0 2 := fun t => c1 h h2 h8 t
  have h10 : ¬ p 0 3 := fun t => c2 h h2 h8 t
  have h11 : p 3 0 := Classical.byContradiction (fun t => c257 h h9 _x15 h7 h4 _x7 t)
  have h12 : p 3 2 := Classical.byContradiction (fun t => c159 h h10 h5 h4 h7 _x15 t)
  exact c67 h h11 h12 h1
theorem c834 (_x21 : p 3 2) (_x2 : p 0 1) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h3 : ¬ p 0 5 := fun t => c4 h h2 _x2 t
  have h4 : ¬ p 0 2 := fun t => c1 h h2 _x2 t
  have h5 : p 1 0 := Classical.byContradiction (fun t => c833 h t _x15)
  have h6 : ¬ p 1 2 := fun t => c26 h h5 t h0
  have h7 : ¬ p 1 1 := fun t => c23 h h5 t h0
  have h8 : p 2 4 := Classical.byContradiction (fun t => c823 h t h7 h6 _x15)
  have h9 : ¬ p 1 5 := fun t => c30 h h5 h0 t
  have h10 : ¬ p 3 0 := fun t => c67 h t _x21 h1
  have h11 : ¬ p 3 1 := fun t => c73 h t _x21 h1
  have h12 : p 2 0 := Classical.byContradiction (fun t => c189 h h3 h9 h6 _x15 t h10)
  have h13 : p 2 5 := Classical.byContradiction (fun t => c258 h h4 _x15 t h9 h7 h11)
  exact c50 h h12 h8 h13
theorem c835 (_x2 : p 0 1) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 1 0 := Classical.byContradiction (fun t => c833 h t _x15)
  have h2 : ¬ p 1 2 := fun t => c26 h h1 t h0
  have h3 : ¬ p 1 1 := fun t => c23 h h1 t h0
  have h4 : p 2 4 := Classical.byContradiction (fun t => c823 h t h3 h2 _x15)
  have h5 : ¬ p 1 5 := fun t => c30 h h1 h0 t
  have h6 : ¬ p 1 3 := fun t => c28 h h1 t h0
  have h7 : p 0 0 := Classical.byContradiction (fun t => c816 h t _x15)
  have h8 : ¬ p 0 3 := fun t => c2 h h7 _x2 t
  have h9 : ¬ p 0 5 := fun t => c4 h h7 _x2 t
  have h10 : ¬ p 3 2 := fun t => c834 h t _x2 _x15
  have h11 : p 2 1 := Classical.byContradiction (fun t => c146 h h8 h6 h3 t _x15 h10)
  have h12 : p 2 3 := Classical.byContradiction (fun t => c195 h h9 h5 h6 t _x15 h10)
  exact c54 h h11 h12 h4
theorem c836 (_x21 : ¬ p 3 2) (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : ¬ p 0 1 := fun t => c835 h t _x15
  have h2 : p 1 0 := Classical.byContradiction (fun t => c833 h t _x15)
  have h3 : ¬ p 1 2 := fun t => c26 h h2 t h0
  have h4 : ¬ p 1 1 := fun t => c23 h h2 t h0
  have h5 : p 2 4 := Classical.byContradiction (fun t => c823 h t h4 h3 _x15)
  have h6 : ¬ p 1 5 := fun t => c30 h h2 h0 t
  have h7 : ¬ p 1 3 := fun t => c28 h h2 t h0
  have h8 : p 2 5 := Classical.byContradiction (fun t => c118 h h1 h4 h6 t _x15 _x21)
  have h9 : p 2 3 := Classical.byContradiction (fun t => c110 h h1 h4 h7 t _x15 _x21)
  exact c60 h h9 h5 h8
theorem c837 (_x15 : ¬ p 2 2) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c833 h t _x15)
  have h3 : ¬ p 1 3 := fun t => c28 h h2 t h0
  have h4 : ¬ p 1 1 := fun t => c23 h h2 t h0
  have h5 : ¬ p 1 2 := fun t => c26 h h2 t h0
  have h6 : ¬ p 0 1 := fun t => c835 h t _x15
  have h7 : p 3 2 := Classical.byContradiction (fun t => c836 h t _x15)
  have h8 : ¬ p 3 0 := fun t => c67 h t h7 h1
  have h9 : ¬ p 3 3 := fun t => c78 h h7 t h1
  have h10 : p 2 0 := Classical.byContradiction (fun t => c105 h h6 h4 h5 _x15 t h8)
  have h11 : p 2 3 := Classical.byContradiction (fun t => c106 h h6 h4 h5 _x15 t h9)
  have h12 : p 2 1 := Classical.byContradiction (fun t => c226 h h6 t _x15 h5 h3 h9)
  exact c42 h h10 h12 h11
theorem c838 (_x17 : p 2 4) (_x22 : ¬ p 3 3) (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x2 : ¬ p 0 1) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h1 : ¬ p 2 3 := fun t => c57 h h0 t _x17
  have h2 : ¬ p 2 5 := fun t => c59 h h0 _x17 t
  exact c119 h _x2 _x8 _x12 h2 h1 _x22
theorem c839 (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h1 : p 2 5 := Classical.byContradiction (fun t => c634 h t _x2 _x12 _x8 _x17)
  have h2 : ¬ p 2 3 := fun t => c58 h h0 t h1
  have h3 : ¬ p 2 0 := fun t => c47 h t h0 h1
  have h4 : ¬ p 2 1 := fun t => c53 h t h0 h1
  have h5 : ¬ p 1 0 := fun t => c467 h t h3 h2 h4 _x8 _x17
  exact c631 h h3 _x2 h5 _x8 _x17
theorem c840 (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x2 : ¬ p 0 1) : False := by
  have h0 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 2 4 := Classical.byContradiction (fun t => c839 h t _x12 _x2 _x8)
  have h3 : ¬ p 2 5 := fun t => c59 h h1 h2 t
  have h4 : ¬ p 2 0 := fun t => c46 h t h1 h2
  have h5 : p 3 3 := Classical.byContradiction (fun t => c838 h h2 t _x12 _x8 _x2)
  have h6 : p 3 0 := Classical.byContradiction (fun t => c117 h _x2 _x8 _x12 h3 h4 t)
  exact c69 h h6 h5 h0
theorem c841 (_x17 : p 2 4) (_x12 : p 1 5) (_x2 : ¬ p 0 1) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h3 : ¬ p 1 2 := fun t => c39 h t h0 _x12
  have h4 : ¬ p 1 0 := fun t => c30 h t h0 _x12
  have h5 : ¬ p 1 3 := fun t => c40 h t h0 _x12
  have h6 : ¬ p 2 1 := fun t => c52 h t h1 _x17
  have h7 : ¬ p 2 3 := fun t => c57 h h1 t _x17
  have h8 : p 3 0 := Classical.byContradiction (fun t => c229 h _x2 h6 h7 h5 h4 t)
  have h9 : p 3 2 := Classical.byContradiction (fun t => c230 h _x2 h6 h7 h5 h3 t)
  exact c67 h h8 h9 h2
theorem c842 (_x8 : ¬ p 1 1) (_x2 : ¬ p 0 1) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h2 : p 1 5 := Classical.byContradiction (fun t => c840 h t _x8 _x2)
  have h3 : ¬ p 1 3 := fun t => c40 h t h1 h2
  have h4 : ¬ p 1 0 := fun t => c30 h t h1 h2
  have h5 : ¬ p 2 4 := fun t => c841 h t h2 _x2
  have h6 : p 2 3 := Classical.byContradiction (fun t => c633 h _x2 h5 h3 _x8 t)
  have h7 : p 2 0 := Classical.byContradiction (fun t => c631 h t _x2 h4 _x8 h5)
  exact c45 h h7 h0 h6
theorem c843 (_x16 : p 2 3) (_x17 : ¬ p 2 4) (_x8 : p 1 1) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : ¬ p 1 5 := fun t => c36 h _x8 h0 t
  have h3 : ¬ p 1 2 := fun t => c32 h _x8 t h0
  have h4 : ¬ p 1 0 := fun t => c23 h t _x8 h0
  have h5 : p 0 2 := Classical.byContradiction (fun t => c777 h t _x17 h4 h3 h1 h2)
  have h6 : ¬ p 2 5 := fun t => c58 h h1 _x16 t
  have h7 : ¬ p 2 0 := fun t => c45 h t h1 _x16
  have h8 : p 0 0 := Classical.byContradiction (fun t => c630 h t h6 _x17 h4 h2)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c643 h t h2 _x17 h7 h4)
  exact c7 h h8 h5 h9
theorem c844 (_x17 : ¬ p 2 4) (_x8 : p 1 1) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : ¬ p 1 2 := fun t => c32 h _x8 t h0
  have h3 : ¬ p 1 5 := fun t => c36 h _x8 h0 t
  have h4 : ¬ p 1 0 := fun t => c23 h t _x8 h0
  have h5 : ¬ p 1 3 := fun t => c34 h _x8 t h0
  have h6 : p 0 2 := Classical.byContradiction (fun t => c777 h t _x17 h4 h2 h1 h3)
  have h7 : ¬ p 2 3 := fun t => c843 h t _x17 _x8
  have h8 : p 0 5 := Classical.byContradiction (fun t => c646 h t h3 _x17 h7 h5)
  have h9 : p 0 0 := Classical.byContradiction (fun t => c629 h t _x17 h5 h4 h7)
  exact c7 h h9 h6 h8
theorem c845 (_x2 : ¬ p 0 1) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h3 : p 1 1 := Classical.byContradiction (fun t => c842 h t _x2)
  have h4 : ¬ p 1 3 := fun t => c34 h h3 t h0
  have h5 : ¬ p 1 5 := fun t => c36 h h3 h0 t
  have h6 : ¬ p 1 2 := fun t => c32 h h3 t h0
  have h7 : p 2 4 := Classical.byContradiction (fun t => c844 h t h3)
  have h8 : ¬ p 2 1 := fun t => c52 h t h1 h7
  have h9 : ¬ p 2 3 := fun t => c57 h h1 t h7
  have h10 : ¬ p 2 5 := fun t => c59 h h1 h7 t
  have h11 : p 3 3 := Classical.byContradiction (fun t => c239 h _x2 h8 h10 h5 h4 t)
  have h12 : p 3 2 := Classical.byContradiction (fun t => c230 h _x2 h8 h9 h4 h6 t)
  exact c78 h h12 h11 h2
theorem c846 (_x1 : ¬ p 0 0) (_x8 : p 1 1) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h3 : p 2 4 := Classical.byContradiction (fun t => c844 h t _x8)
  have h4 : ¬ p 2 0 := fun t => c46 h t h1 h3
  have h5 : ¬ p 2 5 := fun t => c59 h h1 h3 t
  have h6 : ¬ p 2 1 := fun t => c52 h t h1 h3
  have h7 : ¬ p 1 2 := fun t => c32 h _x8 t h0
  have h8 : ¬ p 1 5 := fun t => c36 h _x8 h0 t
  have h9 : ¬ p 1 0 := fun t => c23 h t _x8 h0
  have h10 : p 3 1 := Classical.byContradiction (fun t => c97 h _x1 h9 h8 h5 h6 t)
  have h11 : p 3 2 := Classical.byContradiction (fun t => c218 h _x1 h4 h5 h8 h7 t)
  exact c73 h h10 h11 h2
theorem c847 (_x8 : p 1 1) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h3 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h4 : ¬ p 1 3 := fun t => c34 h _x8 t h0
  have h5 : ¬ p 1 5 := fun t => c36 h _x8 h0 t
  have h6 : ¬ p 1 2 := fun t => c32 h _x8 t h0
  have h7 : p 2 4 := Classical.byContradiction (fun t => c844 h t _x8)
  have h8 : ¬ p 2 3 := fun t => c57 h h1 t h7
  have h9 : ¬ p 2 5 := fun t => c59 h h1 h7 t
  have h10 : ¬ p 2 0 := fun t => c46 h t h1 h7
  have h11 : p 0 0 := Classical.byContradiction (fun t => c846 h t _x8)
  have h12 : ¬ p 0 2 := fun t => c1 h h11 h2 t
  have h13 : ¬ p 0 3 := fun t => c2 h h11 h2 t
  have h14 : p 3 0 := Classical.byContradiction (fun t => c129 h h12 h6 h4 h8 h10 t)
  have h15 : p 3 2 := Classical.byContradiction (fun t => c279 h h13 h8 h9 h5 h6 t)
  exact c67 h h14 h15 h3
theorem c848 (_x9 : ¬ p 1 2) (_x1 : p 0 0) (_x6 : ¬ p 0 5) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : ¬ p 1 1 := fun t => c847 h t
  have h3 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h4 : ¬ p 0 3 := fun t => c2 h _x1 h0 t
  have h5 : ¬ p 0 2 := fun t => c1 h _x1 h0 t
  have h6 : p 2 4 := Classical.byContradiction (fun t => c777 h h5 t _x7 _x9 h1 _x12)
  have h7 : ¬ p 2 1 := fun t => c52 h t h1 h6
  have h8 : ¬ p 2 3 := fun t => c57 h h1 t h6
  have h9 : ¬ p 2 5 := fun t => c59 h h1 h6 t
  have h10 : p 3 2 := Classical.byContradiction (fun t => c306 h _x6 h9 h7 h2 _x9 t)
  have h11 : p 3 0 := Classical.byContradiction (fun t => c265 h h4 h8 h7 h2 _x7 t)
  exact c67 h h11 h10 h3
theorem c849 (_x18 : ¬ p 2 5) (_x1 : p 0 0) (_x6 : ¬ p 0 5) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h2 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h3 : ¬ p 1 1 := fun t => c847 h t
  have h4 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c848 h t _x1 _x6 _x7 _x12)
  have h6 : ¬ p 1 3 := fun t => c37 h h5 t h1
  have h7 : ¬ p 0 3 := fun t => c2 h _x1 h0 t
  have h8 : p 2 4 := Classical.byContradiction (fun t => c642 h h7 _x18 _x12 t h6)
  have h9 : ¬ p 2 1 := fun t => c52 h t h2 h8
  have h10 : ¬ p 2 3 := fun t => c57 h h2 t h8
  have h11 : p 3 1 := Classical.byContradiction (fun t => c194 h _x6 _x12 h6 h10 h9 t)
  have h12 : p 3 0 := Classical.byContradiction (fun t => c305 h _x6 _x18 h9 h3 _x7 t)
  exact c64 h h12 h11 h4
theorem c850 (_x1 : p 0 0) (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x7 : ¬ p 1 0) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h2 : p 1 2 := Classical.byContradiction (fun t => c848 h t _x1 _x6 _x7 _x12)
  have h3 : ¬ p 1 3 := fun t => c37 h h2 t h1
  have h4 : p 2 5 := Classical.byContradiction (fun t => c849 h t _x1 _x6 _x7 _x12)
  have h5 : ¬ p 2 3 := fun t => c58 h h0 t h4
  have h6 : ¬ p 2 4 := fun t => c59 h h0 t h4
  exact c646 h _x6 _x12 h6 h5 h3
theorem c851 (_x18 : p 2 5) (_x6 : ¬ p 0 5) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h1 : ¬ p 2 0 := fun t => c47 h t h0 _x18
  have h2 : ¬ p 2 4 := fun t => c59 h h0 t _x18
  exact c643 h _x6 _x12 h2 h1 _x7
theorem c852 (_x6 : ¬ p 0 5) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) : False := by
  have h0 : ¬ p 1 1 := fun t => c847 h t
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : ¬ p 0 0 := fun t => c850 h t _x6 _x12 _x7
  have h3 : ¬ p 2 5 := fun t => c851 h t _x6 _x7 _x12
  have h4 : p 2 4 := Classical.byContradiction (fun t => c630 h h2 h3 t _x7 _x12)
  have h5 : ¬ p 2 1 := fun t => c52 h t h1 h4
  have h6 : ¬ p 2 3 := fun t => c57 h h1 t h4
  have h7 : p 3 0 := Classical.byContradiction (fun t => c305 h _x6 h3 h5 h0 _x7 t)
  have h8 : p 3 1 := Classical.byContradiction (fun t => c97 h h2 _x7 _x12 h3 h5 t)
  have h9 : p 3 3 := Classical.byContradiction (fun t => c187 h _x6 _x12 h0 h5 h6 t)
  exact c62 h h7 h8 h9
theorem c853 (_x18 : ¬ p 2 5) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c852 h t _x7 _x12)
  have h4 : ¬ p 0 3 := fun t => c15 h h0 t h3
  have h5 : ¬ p 0 0 := fun t => c4 h t h0 h3
  have h6 : p 2 4 := Classical.byContradiction (fun t => c630 h h5 _x18 t _x7 _x12)
  have h7 : ¬ p 2 1 := fun t => c52 h t h1 h6
  have h8 : ¬ p 2 3 := fun t => c57 h h1 t h6
  have h9 : p 3 1 := Classical.byContradiction (fun t => c97 h h5 _x7 _x12 _x18 h7 t)
  have h10 : p 3 0 := Classical.byContradiction (fun t => c277 h h4 h8 _x18 _x12 _x7 t)
  exact c64 h h10 h9 h2
theorem c854 (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) : False := by
  have h0 : ¬ p 1 1 := fun t => c847 h t
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h3 : p 0 5 := Classical.byContradiction (fun t => c852 h t _x7 _x12)
  have h4 : ¬ p 0 0 := fun t => c4 h t h2 h3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c853 h t _x7 _x12)
  have h6 : ¬ p 2 4 := fun t => c59 h h1 t h5
  have h7 : ¬ p 2 1 := fun t => c53 h t h1 h5
  exact c627 h h4 h6 _x7 h7 h0
theorem c855 (_x18 : p 2 5) (_x7 : p 1 0) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h1 : ¬ p 1 1 := fun t => c847 h t
  have h2 : ¬ p 2 3 := fun t => c58 h h0 t _x18
  have h3 : ¬ p 2 0 := fun t => c47 h t h0 _x18
  have h4 : ¬ p 2 4 := fun t => c59 h h0 t _x18
  have h5 : ¬ p 2 1 := fun t => c53 h t h0 _x18
  exact c467 h _x7 h3 h2 h5 h1 h4
theorem c856 (_x17 : ¬ p 2 4) (_x12 : ¬ p 1 5) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h2 : p 1 0 := Classical.byContradiction (fun t => c854 h t _x12)
  have h3 : ¬ p 2 5 := fun t => c855 h t h2
  have h4 : ¬ p 1 2 := fun t => c26 h h2 t h0
  have h5 : ¬ p 1 3 := fun t => c28 h h2 t h0
  have h6 : p 0 2 := Classical.byContradiction (fun t => c638 h t h4 h3 _x12 _x17)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c642 h t h3 _x12 _x17 h5)
  exact c11 h h1 h6 h7
theorem c857 (_x12 : ¬ p 1 5) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  have h1 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h3 : ¬ p 1 1 := fun t => c847 h t
  have h4 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c854 h t _x12)
  have h6 : ¬ p 1 3 := fun t => c28 h h5 t h0
  have h7 : ¬ p 1 2 := fun t => c26 h h5 t h0
  have h8 : p 2 4 := Classical.byContradiction (fun t => c856 h t _x12)
  have h9 : ¬ p 2 1 := fun t => c52 h t h1 h8
  have h10 : ¬ p 2 3 := fun t => c57 h h1 t h8
  have h11 : ¬ p 2 0 := fun t => c46 h t h1 h8
  have h12 : p 0 0 := Classical.byContradiction (fun t => c810 h h11 h9 h6 h3 t)
  have h13 : ¬ p 0 2 := fun t => c1 h h12 h2 t
  have h14 : ¬ p 0 3 := fun t => c2 h h12 h2 t
  have h15 : p 3 1 := Classical.byContradiction (fun t => c130 h h13 h7 h6 h10 h9 t)
  have h16 : p 3 2 := Classical.byContradiction (fun t => c266 h h14 h10 h9 h3 h7 t)
  exact c73 h h15 h16 h4
theorem c858 (_x10 : p 1 3) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c857 h t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  exact c40 h _x10 h1 h0
theorem c859 (_x7 : p 1 0) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c857 h t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  exact c30 h _x7 h1 h0
theorem c860 (_x9 : p 1 2) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c857 h t)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c800 h t)
  exact c39 h _x9 h1 h0
theorem c861 (_x17 : p 2 4) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  have h2 : ¬ p 1 3 := fun t => c858 h t
  have h3 : ¬ p 1 1 := fun t => c847 h t
  have h4 : ¬ p 1 2 := fun t => c860 h t
  have h5 : p 3 5 := Classical.byContradiction (fun t => c738 h t)
  have h6 : ¬ p 2 1 := fun t => c52 h t h0 _x17
  have h7 : ¬ p 2 3 := fun t => c57 h h0 t _x17
  have h8 : ¬ p 2 0 := fun t => c46 h t h0 _x17
  have h9 : p 0 0 := Classical.byContradiction (fun t => c810 h h8 h6 h2 h3 t)
  have h10 : ¬ p 0 2 := fun t => c1 h h9 h1 t
  have h11 : ¬ p 0 3 := fun t => c2 h h9 h1 t
  have h12 : p 3 1 := Classical.byContradiction (fun t => c130 h h10 h4 h2 h7 h6 t)
  have h13 : p 3 2 := Classical.byContradiction (fun t => c266 h h11 h7 h6 h3 h4 t)
  exact c73 h h12 h13 h5
theorem c862 (_x4 : ¬ p 0 3) : False := by
  have h0 : ¬ p 1 1 := fun t => c847 h t
  have h1 : ¬ p 1 3 := fun t => c858 h t
  have h2 : ¬ p 2 4 := fun t => c861 h t
  have h3 : ¬ p 1 0 := fun t => c859 h t
  have h4 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  have h5 : p 2 1 := Classical.byContradiction (fun t => c640 h _x4 h2 h1 t h0)
  have h6 : p 2 0 := Classical.byContradiction (fun t => c639 h _x4 h2 h1 t h3)
  exact c41 h h6 h5 h4
theorem c863 (_x1 : p 0 0) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c862 h t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c845 h t)
  exact c2 h _x1 h1 h0
theorem c867 (_x16 : ¬ p 2 3) : False := by
  have h0 : ¬ p 0 0 := fun t => c863 h t
  have h1 : ¬ p 1 0 := fun t => c859 h t
  have h2 : ¬ p 1 3 := fun t => c858 h t
  have h3 : ¬ p 2 4 := fun t => c861 h t
  exact c629 h h0 h3 h2 h1 _x16
theorem c868 (_x14 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 0 := fun t => c863 h t
  have h1 : ¬ p 1 1 := fun t => c847 h t
  have h2 : ¬ p 1 0 := fun t => c859 h t
  have h3 : ¬ p 2 4 := fun t => c861 h t
  exact c627 h h0 h3 h2 _x14 h1
theorem impossible  : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c868 h t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c867 h t)
  have h2 : p 2 2 := Classical.byContradiction (fun t => c837 h t)
  exact c51 h h0 h2 h1
#print axioms impossible
end A5.Gap4
