import A5SevenCircS04
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c837 (_x6 : p 0 6) (_x3 : p 0 3) (_x12 : p 2 3) (_x7 : p 1 2) (_x10 : p 1 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 3 2 1 5 6 (by decide)).1 _x6 _x3 _x12 _x7 _x10 _x21
theorem c840 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 2 1 6 5 (by decide)).2 _x5 _x3 _x12 _x7 _x11 _x21
theorem c842 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 3 2 5 1 6 (by decide)).2 _x6 _x3 _x12 _x14 _x10 _x11
theorem c844 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 3 2 6 1 5 (by decide)).2 _x5 _x3 _x12 _x15 _x11 _x10
theorem c845 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 3 5 1 2 6 (by decide)).1 _x6 _x3 _x17 _x10 _x7 _x15
theorem c846 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 3 5 1 2 6 (by decide)).2 _x6 _x3 _x17 _x10 _x7 _x15
theorem c847 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x14 : p 2 5) (_x7 : p 1 2) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 3 5 2 1 6 (by decide)).1 _x6 _x3 _x17 _x14 _x7 _x11
theorem c850 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 3 6 1 2 5 (by decide)).2 _x5 _x3 _x18 _x11 _x7 _x14
theorem c852 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 3 6 2 1 5 (by decide)).2 _x5 _x3 _x18 _x15 _x7 _x10
theorem c854 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 5 1 2 3 6 (by decide)).2 _x6 _x5 _x10 _x7 _x12 _x18
theorem c856 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 5 1 3 2 6 (by decide)).2 _x6 _x5 _x10 _x8 _x12 _x15
theorem c859 (_x6 : p 0 6) (_x5 : p 0 5) (_x14 : p 2 5) (_x12 : p 2 3) (_x8 : p 1 3) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 5 2 3 1 6 (by decide)).1 _x6 _x5 _x14 _x12 _x8 _x11
theorem c861 (_x6 : p 0 6) (_x5 : p 0 5) (_x17 : p 3 5) (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 5 3 1 2 6 (by decide)).1 _x6 _x5 _x17 _x8 _x7 _x15
theorem c864 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 5 3 2 1 6 (by decide)).2 _x6 _x5 _x17 _x12 _x7 _x11
theorem c868 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 1 2 4 6 5 (by decide)).2 _x5 _x1 _x7 _x13 _x20 _x21
theorem c869 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 2 5 4 6 (by decide)).1 _x6 _x1 _x7 _x14 _x19 _x20
theorem c870 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 2 5 4 6 (by decide)).2 _x6 _x1 _x7 _x14 _x19 _x20
theorem c871 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 2 5 6 4 (by decide)).1 _x4 _x1 _x7 _x14 _x21 _x20
theorem c872 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 2 5 6 4 (by decide)).2 _x4 _x1 _x7 _x14 _x21 _x20
theorem c874 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 2 6 4 5 (by decide)).2 _x5 _x1 _x7 _x15 _x20 _x19
theorem c875 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x15 : p 2 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 1 2 6 5 4 (by decide)).1 _x4 _x1 _x7 _x15 _x21 _x19
theorem c876 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 2 6 5 4 (by decide)).2 _x4 _x1 _x7 _x15 _x21 _x19
theorem c878 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 1 4 2 5 6 (by decide)).2 _x6 _x1 _x9 _x13 _x14 _x21
theorem c881 (_x6 : p 0 6) (_x1 : p 0 1) (_x9 : p 1 4) (_x19 : p 4 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 4 5 2 6 (by decide)).1 _x6 _x1 _x9 _x19 _x14 _x15
theorem c883 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x19 : p 4 5) (_x21 : p 5 6) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 4 5 6 2 (by decide)).1 _x2 _x1 _x9 _x19 _x21 _x15
theorem c886 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 1 4 6 2 5 (by decide)).2 _x5 _x1 _x9 _x20 _x15 _x14
theorem c887 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x20 : p 4 6) (_x21 : p 5 6) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 1 4 6 5 2 (by decide)).1 _x2 _x1 _x9 _x20 _x21 _x14
theorem c891 (_x4 : p 0 4) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x15 : p 2 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 5 2 6 4 (by decide)).1 _x4 _x1 _x10 _x14 _x15 _x20
theorem c892 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 5 2 6 4 (by decide)).2 _x4 _x1 _x10 _x14 _x15 _x20
theorem c893 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 5 4 2 6 (by decide)).1 _x6 _x1 _x10 _x19 _x13 _x15
theorem c895 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 1 5 4 6 2 (by decide)).1 _x2 _x1 _x10 _x19 _x20 _x15
theorem c896 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 1 5 4 6 2 (by decide)).2 _x2 _x1 _x10 _x19 _x20 _x15
theorem c899 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x20 : p 4 6) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 1 5 6 4 2 (by decide)).1 _x2 _x1 _x10 _x21 _x20 _x13
theorem c900 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 5 6 4 2 (by decide)).2 _x2 _x1 _x10 _x21 _x20 _x13
theorem c904 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 6 2 5 4 (by decide)).2 _x4 _x1 _x11 _x15 _x14 _x19
theorem c906 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 1 6 4 2 5 (by decide)).2 _x5 _x1 _x11 _x20 _x13 _x14
theorem c907 (_x2 : p 0 2) (_x1 : p 0 1) (_x11 : p 1 6) (_x20 : p 4 6) (_x19 : p 4 5) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 1 6 4 5 2 (by decide)).1 _x2 _x1 _x11 _x20 _x19 _x14
theorem c909 (_x4 : p 0 4) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x14 : p 2 5) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 1 6 5 2 4 (by decide)).1 _x4 _x1 _x11 _x21 _x14 _x13
theorem c911 (_x2 : p 0 2) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x19 : p 4 5) (_x13 : p 2 4) : False := by
  exact (h.ban6 0 1 6 5 4 2 (by decide)).1 _x2 _x1 _x11 _x21 _x19 _x13
theorem c912 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban6 0 1 6 5 4 2 (by decide)).2 _x2 _x1 _x11 _x21 _x19 _x13
theorem c914 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 1 4 5 6 (by decide)).2 _x6 _x2 _x7 _x9 _x19 _x21
theorem c916 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 1 4 6 5 (by decide)).2 _x5 _x2 _x7 _x9 _x20 _x21
theorem c917 (_x6 : p 0 6) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 2 1 5 4 6 (by decide)).1 _x6 _x2 _x7 _x10 _x19 _x20
theorem c918 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 2 1 5 4 6 (by decide)).2 _x6 _x2 _x7 _x10 _x19 _x20
theorem c919 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 2 1 5 6 4 (by decide)).1 _x4 _x2 _x7 _x10 _x21 _x20
theorem c920 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 2 1 5 6 4 (by decide)).2 _x4 _x2 _x7 _x10 _x21 _x20
theorem c923 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 1 6 5 4 (by decide)).1 _x4 _x2 _x7 _x11 _x21 _x19
theorem c924 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 2 1 6 5 4 (by decide)).2 _x4 _x2 _x7 _x11 _x21 _x19
theorem c926 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 4 1 5 6 (by decide)).2 _x6 _x2 _x13 _x9 _x10 _x21
theorem c928 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 2 4 1 6 5 (by decide)).2 _x5 _x2 _x13 _x9 _x11 _x21
theorem c929 (_x6 : p 0 6) (_x2 : p 0 2) (_x13 : p 2 4) (_x19 : p 4 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 2 4 5 1 6 (by decide)).1 _x6 _x2 _x13 _x19 _x10 _x11
theorem c934 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 2 5 1 4 6 (by decide)).2 _x6 _x2 _x14 _x10 _x9 _x20
theorem c936 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 2 5 1 6 4 (by decide)).2 _x4 _x2 _x14 _x10 _x11 _x20
theorem c937 (_x6 : p 0 6) (_x2 : p 0 2) (_x14 : p 2 5) (_x19 : p 4 5) (_x9 : p 1 4) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 2 5 4 1 6 (by decide)).1 _x6 _x2 _x14 _x19 _x9 _x11
theorem c943 (_x4 : p 0 4) (_x2 : p 0 2) (_x15 : p 2 6) (_x11 : p 1 6) (_x10 : p 1 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 2 6 1 5 4 (by decide)).1 _x4 _x2 _x15 _x11 _x10 _x19
theorem c946 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 2 6 4 1 5 (by decide)).2 _x5 _x2 _x15 _x20 _x9 _x10
theorem c948 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban6 0 2 6 5 1 4 (by decide)).2 _x4 _x2 _x15 _x21 _x10 _x9
theorem c950 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 1 2 5 6 (by decide)).2 _x6 _x4 _x9 _x7 _x14 _x21
theorem c952 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 1 2 6 5 (by decide)).2 _x5 _x4 _x9 _x7 _x15 _x21
theorem c954 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 4 1 5 2 6 (by decide)).2 _x6 _x4 _x9 _x10 _x14 _x15
theorem c955 (_x5 : p 0 5) (_x4 : p 0 4) (_x9 : p 1 4) (_x11 : p 1 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban6 0 4 1 6 2 5 (by decide)).1 _x5 _x4 _x9 _x11 _x15 _x14
theorem c956 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban6 0 4 1 6 2 5 (by decide)).2 _x5 _x4 _x9 _x11 _x15 _x14
theorem c958 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 2 1 5 6 (by decide)).2 _x6 _x4 _x13 _x7 _x10 _x21
theorem c960 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 2 1 6 5 (by decide)).2 _x5 _x4 _x13 _x7 _x11 _x21
theorem c961 (_x6 : p 0 6) (_x4 : p 0 4) (_x13 : p 2 4) (_x14 : p 2 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 4 2 5 1 6 (by decide)).1 _x6 _x4 _x13 _x14 _x10 _x11
theorem c962 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 4 2 5 1 6 (by decide)).2 _x6 _x4 _x13 _x14 _x10 _x11
theorem c963 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x15 : p 2 6) (_x11 : p 1 6) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 4 2 6 1 5 (by decide)).1 _x5 _x4 _x13 _x15 _x11 _x10
theorem c964 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 4 2 6 1 5 (by decide)).2 _x5 _x4 _x13 _x15 _x11 _x10
theorem c965 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 4 5 1 2 6 (by decide)).1 _x6 _x4 _x19 _x10 _x7 _x15
theorem c966 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 4 5 1 2 6 (by decide)).2 _x6 _x4 _x19 _x10 _x7 _x15
theorem c968 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 4 5 2 1 6 (by decide)).2 _x6 _x4 _x19 _x14 _x7 _x11
theorem c975 (_x6 : p 0 6) (_x5 : p 0 5) (_x10 : p 1 5) (_x9 : p 1 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban6 0 5 1 4 2 6 (by decide)).1 _x6 _x5 _x10 _x9 _x13 _x15
theorem c976 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban6 0 5 1 4 2 6 (by decide)).2 _x6 _x5 _x10 _x9 _x13 _x15
theorem c977 (_x6 : p 0 6) (_x5 : p 0 5) (_x14 : p 2 5) (_x7 : p 1 2) (_x9 : p 1 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 5 2 1 4 6 (by decide)).1 _x6 _x5 _x14 _x7 _x9 _x20
theorem c979 (_x6 : p 0 6) (_x5 : p 0 5) (_x14 : p 2 5) (_x13 : p 2 4) (_x9 : p 1 4) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 5 2 4 1 6 (by decide)).1 _x6 _x5 _x14 _x13 _x9 _x11
theorem c980 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 5 2 4 1 6 (by decide)).2 _x6 _x5 _x14 _x13 _x9 _x11
theorem c984 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 5 4 2 1 6 (by decide)).2 _x6 _x5 _x19 _x13 _x7 _x11
theorem c988 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 1 3 4 6 5 (by decide)).2 _x5 _x1 _x8 _x16 _x20 _x21
theorem c991 (_x4 : p 0 4) (_x1 : p 0 1) (_x8 : p 1 3) (_x17 : p 3 5) (_x21 : p 5 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 3 5 6 4 (by decide)).1 _x4 _x1 _x8 _x17 _x21 _x20
theorem c992 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 3 5 6 4 (by decide)).2 _x4 _x1 _x8 _x17 _x21 _x20
theorem c993 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x20 : p 4 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 1 3 6 4 5 (by decide)).1 _x5 _x1 _x8 _x18 _x20 _x19
theorem c994 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 3 6 4 5 (by decide)).2 _x5 _x1 _x8 _x18 _x20 _x19
theorem c995 (_x4 : p 0 4) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 1 3 6 5 4 (by decide)).1 _x4 _x1 _x8 _x18 _x21 _x19
theorem c996 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 3 6 5 4 (by decide)).2 _x4 _x1 _x8 _x18 _x21 _x19
theorem c997 (_x6 : p 0 6) (_x1 : p 0 1) (_x9 : p 1 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 1 4 3 5 6 (by decide)).1 _x6 _x1 _x9 _x16 _x17 _x21
theorem c1003 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 4) (_x19 : p 4 5) (_x21 : p 5 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 4 5 6 3 (by decide)).1 _x3 _x1 _x9 _x19 _x21 _x18
theorem c1008 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 4 6 5 3 (by decide)).2 _x3 _x1 _x9 _x20 _x21 _x17
theorem c1009 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x17 : p 3 5) (_x16 : p 3 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 1 5 3 4 6 (by decide)).1 _x6 _x1 _x10 _x17 _x16 _x20
theorem c1010 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 5 3 4 6 (by decide)).2 _x6 _x1 _x10 _x17 _x16 _x20
theorem c1012 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 1 5 3 6 4 (by decide)).2 _x4 _x1 _x10 _x17 _x18 _x20
theorem c1013 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x16 : p 3 4) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 5 4 3 6 (by decide)).1 _x6 _x1 _x10 _x19 _x16 _x18
theorem c1014 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 1 5 4 3 6 (by decide)).2 _x6 _x1 _x10 _x19 _x16 _x18
theorem c1015 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x20 : p 4 6) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 1 5 4 6 3 (by decide)).1 _x3 _x1 _x10 _x19 _x20 _x18
theorem c1017 (_x4 : p 0 4) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x18 : p 3 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 5 6 3 4 (by decide)).1 _x4 _x1 _x10 _x21 _x18 _x16
theorem c1018 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 5 6 3 4 (by decide)).2 _x4 _x1 _x10 _x21 _x18 _x16
theorem c1019 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x20 : p 4 6) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 5 6 4 3 (by decide)).1 _x3 _x1 _x10 _x21 _x20 _x16
theorem c1022 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) (_x16 : ¬ p 3 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 1 6 3 4 5 (by decide)).2 _x5 _x1 _x11 _x18 _x16 _x19
theorem c1023 (_x4 : p 0 4) (_x1 : p 0 1) (_x11 : p 1 6) (_x18 : p 3 6) (_x17 : p 3 5) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 1 6 3 5 4 (by decide)).1 _x4 _x1 _x11 _x18 _x17 _x19
theorem c1025 (_x5 : p 0 5) (_x1 : p 0 1) (_x11 : p 1 6) (_x20 : p 4 6) (_x16 : p 3 4) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 1 6 4 3 5 (by decide)).1 _x5 _x1 _x11 _x20 _x16 _x17
theorem c1026 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x16 : ¬ p 3 4) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 6 4 3 5 (by decide)).2 _x5 _x1 _x11 _x20 _x16 _x17
theorem c1027 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x20 : p 4 6) (_x19 : p 4 5) (_x17 : p 3 5) : False := by
  exact (h.ban6 0 1 6 4 5 3 (by decide)).1 _x3 _x1 _x11 _x20 _x19 _x17
theorem c1028 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban6 0 1 6 4 5 3 (by decide)).2 _x3 _x1 _x11 _x20 _x19 _x17
theorem c1029 (_x4 : p 0 4) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x17 : p 3 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 6 5 3 4 (by decide)).1 _x4 _x1 _x11 _x21 _x17 _x16
theorem c1030 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x17 : ¬ p 3 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 6 5 3 4 (by decide)).2 _x4 _x1 _x11 _x21 _x17 _x16
theorem c1031 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x19 : p 4 5) (_x16 : p 3 4) : False := by
  exact (h.ban6 0 1 6 5 4 3 (by decide)).1 _x3 _x1 _x11 _x21 _x19 _x16
theorem c1032 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban6 0 1 6 5 4 3 (by decide)).2 _x3 _x1 _x11 _x21 _x19 _x16
theorem c1033 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x9 : p 1 4) (_x19 : p 4 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 3 1 4 5 6 (by decide)).1 _x6 _x3 _x8 _x9 _x19 _x21
theorem c1036 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 1 4 6 5 (by decide)).2 _x5 _x3 _x8 _x9 _x20 _x21
theorem c1038 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 1 5 4 6 (by decide)).2 _x6 _x3 _x8 _x10 _x19 _x20
theorem c1040 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 1 5 6 4 (by decide)).2 _x4 _x3 _x8 _x10 _x21 _x20
theorem c1042 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 1 6 4 5 (by decide)).2 _x5 _x3 _x8 _x11 _x20 _x19
theorem c1043 (_x4 : p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) (_x11 : p 1 6) (_x21 : p 5 6) (_x19 : p 4 5) : False := by
  exact (h.ban6 0 3 1 6 5 4 (by decide)).1 _x4 _x3 _x8 _x11 _x21 _x19
theorem c1044 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 1 6 5 4 (by decide)).2 _x4 _x3 _x8 _x11 _x21 _x19
theorem c1045 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x9 : p 1 4) (_x10 : p 1 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 3 4 1 5 6 (by decide)).1 _x6 _x3 _x16 _x9 _x10 _x21
theorem c1046 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 4 1 5 6 (by decide)).2 _x6 _x3 _x16 _x9 _x10 _x21
theorem c1048 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 3 4 1 6 5 (by decide)).2 _x5 _x3 _x16 _x9 _x11 _x21
theorem c1049 (_x6 : p 0 6) (_x3 : p 0 3) (_x16 : p 3 4) (_x19 : p 4 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 3 4 5 1 6 (by decide)).1 _x6 _x3 _x16 _x19 _x10 _x11
theorem c1051 (_x5 : p 0 5) (_x3 : p 0 3) (_x16 : p 3 4) (_x20 : p 4 6) (_x11 : p 1 6) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 3 4 6 1 5 (by decide)).1 _x5 _x3 _x16 _x20 _x11 _x10
theorem c1052 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x16 : ¬ p 3 4) (_x20 : ¬ p 4 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 3 4 6 1 5 (by decide)).2 _x5 _x3 _x16 _x20 _x11 _x10
theorem c1053 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x10 : p 1 5) (_x9 : p 1 4) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 5 1 4 6 (by decide)).1 _x6 _x3 _x17 _x10 _x9 _x20
theorem c1055 (_x4 : p 0 4) (_x3 : p 0 3) (_x17 : p 3 5) (_x10 : p 1 5) (_x11 : p 1 6) (_x20 : p 4 6) : False := by
  exact (h.ban6 0 3 5 1 6 4 (by decide)).1 _x4 _x3 _x17 _x10 _x11 _x20
theorem c1056 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x17 : ¬ p 3 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban6 0 3 5 1 6 4 (by decide)).2 _x4 _x3 _x17 _x10 _x11 _x20
theorem c1057 (_x6 : p 0 6) (_x3 : p 0 3) (_x17 : p 3 5) (_x19 : p 4 5) (_x9 : p 1 4) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 3 5 4 1 6 (by decide)).1 _x6 _x3 _x17 _x19 _x9 _x11
theorem c1062 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 6 1 4 5 (by decide)).2 _x5 _x3 _x18 _x11 _x9 _x19
theorem c1064 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban6 0 3 6 1 5 4 (by decide)).2 _x4 _x3 _x18 _x11 _x10 _x19
theorem c1067 (_x4 : p 0 4) (_x3 : p 0 3) (_x18 : p 3 6) (_x21 : p 5 6) (_x10 : p 1 5) (_x9 : p 1 4) : False := by
  exact (h.ban6 0 3 6 5 1 4 (by decide)).1 _x4 _x3 _x18 _x21 _x10 _x9
theorem c1070 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 1 3 5 6 (by decide)).2 _x6 _x4 _x9 _x8 _x17 _x21
theorem c1071 (_x5 : p 0 5) (_x4 : p 0 4) (_x9 : p 1 4) (_x8 : p 1 3) (_x18 : p 3 6) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 4 1 3 6 5 (by decide)).1 _x5 _x4 _x9 _x8 _x18 _x21
theorem c1073 (_x6 : p 0 6) (_x4 : p 0 4) (_x9 : p 1 4) (_x10 : p 1 5) (_x17 : p 3 5) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 4 1 5 3 6 (by decide)).1 _x6 _x4 _x9 _x10 _x17 _x18
theorem c1074 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 4 1 5 3 6 (by decide)).2 _x6 _x4 _x9 _x10 _x17 _x18
theorem c1077 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x8 : p 1 3) (_x10 : p 1 5) (_x21 : p 5 6) : False := by
  exact (h.ban6 0 4 3 1 5 6 (by decide)).1 _x6 _x4 _x16 _x8 _x10 _x21
theorem c1078 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 3 1 5 6 (by decide)).2 _x6 _x4 _x16 _x8 _x10 _x21
theorem c1080 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban6 0 4 3 1 6 5 (by decide)).2 _x5 _x4 _x16 _x8 _x11 _x21
theorem c1081 (_x6 : p 0 6) (_x4 : p 0 4) (_x16 : p 3 4) (_x17 : p 3 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 4 3 5 1 6 (by decide)).1 _x6 _x4 _x16 _x17 _x10 _x11
theorem c1084 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x16 : ¬ p 3 4) (_x18 : ¬ p 3 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban6 0 4 3 6 1 5 (by decide)).2 _x5 _x4 _x16 _x18 _x11 _x10
theorem c1085 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x10 : p 1 5) (_x8 : p 1 3) (_x18 : p 3 6) : False := by
  exact (h.ban6 0 4 5 1 3 6 (by decide)).1 _x6 _x4 _x19 _x10 _x8 _x18
theorem c1086 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban6 0 4 5 1 3 6 (by decide)).2 _x6 _x4 _x19 _x10 _x8 _x18
theorem c1087 (_x6 : p 0 6) (_x4 : p 0 4) (_x19 : p 4 5) (_x17 : p 3 5) (_x8 : p 1 3) (_x11 : p 1 6) : False := by
  exact (h.ban6 0 4 5 3 1 6 (by decide)).1 _x6 _x4 _x19 _x17 _x8 _x11
theorem c1088 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x19 : ¬ p 4 5) (_x17 : ¬ p 3 5) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban6 0 4 5 3 1 6 (by decide)).2 _x6 _x4 _x19 _x17 _x8 _x11
theorem c1091 (_x5 : p 0 5) (_x4 : p 0 4) (_x20 : p 4 6) (_x18 : p 3 6) (_x8 : p 1 3) (_x10 : p 1 5) : False := by
  exact (h.ban6 0 4 6 3 1 5 (by decide)).1 _x5 _x4 _x20 _x18 _x8 _x10
end A5.SevenCirc
