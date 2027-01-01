import A5Cert03
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c806 : p 0 7 → p 0 1 → p 1 4 → p 2 4 → p 2 5 → p 5 7 → False :=
  (h 0 1 4 2 5 7 (by decide)).1
theorem c807 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 1 4 2 7 5 (by decide)).2
theorem c808 : p 0 5 → p 0 1 → p 1 4 → p 2 4 → p 2 7 → p 5 7 → False :=
  (h 0 1 4 2 7 5 (by decide)).1
theorem c809 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 1 4 5 2 7 (by decide)).2
theorem c810 : p 0 7 → p 0 1 → p 1 4 → p 4 5 → p 2 5 → p 2 7 → False :=
  (h 0 1 4 5 2 7 (by decide)).1
theorem c811 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 2 7 → False :=
  (h 0 1 4 5 7 2 (by decide)).2
theorem c812 : p 0 2 → p 0 1 → p 1 4 → p 4 5 → p 5 7 → p 2 7 → False :=
  (h 0 1 4 5 7 2 (by decide)).1
theorem c813 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 0 1 4 7 2 5 (by decide)).2
theorem c814 : p 0 5 → p 0 1 → p 1 4 → p 4 7 → p 2 7 → p 2 5 → False :=
  (h 0 1 4 7 2 5 (by decide)).1
theorem c815 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 2 5 → False :=
  (h 0 1 4 7 5 2 (by decide)).2
theorem c816 : p 0 2 → p 0 1 → p 1 4 → p 4 7 → p 5 7 → p 2 5 → False :=
  (h 0 1 4 7 5 2 (by decide)).1
theorem c817 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 1 5 2 4 7 (by decide)).2
theorem c818 : p 0 7 → p 0 1 → p 1 5 → p 2 5 → p 2 4 → p 4 7 → False :=
  (h 0 1 5 2 4 7 (by decide)).1
theorem c819 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 0 1 5 2 7 4 (by decide)).2
theorem c820 : p 0 4 → p 0 1 → p 1 5 → p 2 5 → p 2 7 → p 4 7 → False :=
  (h 0 1 5 2 7 4 (by decide)).1
theorem c821 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 1 5 4 2 7 (by decide)).2
theorem c822 : p 0 7 → p 0 1 → p 1 5 → p 4 5 → p 2 4 → p 2 7 → False :=
  (h 0 1 5 4 2 7 (by decide)).1
theorem c823 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 2 7 → False :=
  (h 0 1 5 4 7 2 (by decide)).2
theorem c824 : p 0 2 → p 0 1 → p 1 5 → p 4 5 → p 4 7 → p 2 7 → False :=
  (h 0 1 5 4 7 2 (by decide)).1
theorem c825 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 4 → False :=
  (h 0 1 5 7 2 4 (by decide)).2
theorem c826 : p 0 4 → p 0 1 → p 1 5 → p 5 7 → p 2 7 → p 2 4 → False :=
  (h 0 1 5 7 2 4 (by decide)).1
theorem c827 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 2 4 → False :=
  (h 0 1 5 7 4 2 (by decide)).2
theorem c828 : p 0 2 → p 0 1 → p 1 5 → p 5 7 → p 4 7 → p 2 4 → False :=
  (h 0 1 5 7 4 2 (by decide)).1
theorem c829 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 0 1 7 2 4 5 (by decide)).2
theorem c830 : p 0 5 → p 0 1 → p 1 7 → p 2 7 → p 2 4 → p 4 5 → False :=
  (h 0 1 7 2 4 5 (by decide)).1
theorem c831 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 0 1 7 2 5 4 (by decide)).2
theorem c832 : p 0 4 → p 0 1 → p 1 7 → p 2 7 → p 2 5 → p 4 5 → False :=
  (h 0 1 7 2 5 4 (by decide)).1
theorem c833 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 0 1 7 4 2 5 (by decide)).2
theorem c834 : p 0 5 → p 0 1 → p 1 7 → p 4 7 → p 2 4 → p 2 5 → False :=
  (h 0 1 7 4 2 5 (by decide)).1
theorem c835 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 2 5 → False :=
  (h 0 1 7 4 5 2 (by decide)).2
theorem c836 : p 0 2 → p 0 1 → p 1 7 → p 4 7 → p 4 5 → p 2 5 → False :=
  (h 0 1 7 4 5 2 (by decide)).1
theorem c837 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 0 1 7 5 2 4 (by decide)).2
theorem c838 : p 0 4 → p 0 1 → p 1 7 → p 5 7 → p 2 5 → p 2 4 → False :=
  (h 0 1 7 5 2 4 (by decide)).1
theorem c839 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 2 4 → False :=
  (h 0 1 7 5 4 2 (by decide)).2
theorem c840 : p 0 2 → p 0 1 → p 1 7 → p 5 7 → p 4 5 → p 2 4 → False :=
  (h 0 1 7 5 4 2 (by decide)).1
theorem c841 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 2 1 4 5 7 (by decide)).2
theorem c842 : p 0 7 → p 0 2 → p 1 2 → p 1 4 → p 4 5 → p 5 7 → False :=
  (h 0 2 1 4 5 7 (by decide)).1
theorem c843 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 2 1 4 7 5 (by decide)).2
theorem c844 : p 0 5 → p 0 2 → p 1 2 → p 1 4 → p 4 7 → p 5 7 → False :=
  (h 0 2 1 4 7 5 (by decide)).1
theorem c845 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 2 1 5 4 7 (by decide)).2
theorem c846 : p 0 7 → p 0 2 → p 1 2 → p 1 5 → p 4 5 → p 4 7 → False :=
  (h 0 2 1 5 4 7 (by decide)).1
theorem c847 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 2 1 5 7 4 (by decide)).2
theorem c848 : p 0 4 → p 0 2 → p 1 2 → p 1 5 → p 5 7 → p 4 7 → False :=
  (h 0 2 1 5 7 4 (by decide)).1
theorem c849 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 0 2 1 7 4 5 (by decide)).2
theorem c850 : p 0 5 → p 0 2 → p 1 2 → p 1 7 → p 4 7 → p 4 5 → False :=
  (h 0 2 1 7 4 5 (by decide)).1
theorem c851 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 0 2 1 7 5 4 (by decide)).2
theorem c852 : p 0 4 → p 0 2 → p 1 2 → p 1 7 → p 5 7 → p 4 5 → False :=
  (h 0 2 1 7 5 4 (by decide)).1
theorem c853 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 2 4 1 5 7 (by decide)).2
theorem c854 : p 0 7 → p 0 2 → p 2 4 → p 1 4 → p 1 5 → p 5 7 → False :=
  (h 0 2 4 1 5 7 (by decide)).1
theorem c855 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 2 4 1 7 5 (by decide)).2
theorem c856 : p 0 5 → p 0 2 → p 2 4 → p 1 4 → p 1 7 → p 5 7 → False :=
  (h 0 2 4 1 7 5 (by decide)).1
theorem c857 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 2 4 5 1 7 (by decide)).2
theorem c858 : p 0 7 → p 0 2 → p 2 4 → p 4 5 → p 1 5 → p 1 7 → False :=
  (h 0 2 4 5 1 7 (by decide)).1
theorem c859 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 5 → False :=
  (h 0 2 4 7 1 5 (by decide)).2
theorem c860 : p 0 5 → p 0 2 → p 2 4 → p 4 7 → p 1 7 → p 1 5 → False :=
  (h 0 2 4 7 1 5 (by decide)).1
theorem c861 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 2 5 1 4 7 (by decide)).2
theorem c862 : p 0 7 → p 0 2 → p 2 5 → p 1 5 → p 1 4 → p 4 7 → False :=
  (h 0 2 5 1 4 7 (by decide)).1
theorem c863 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 7 → ¬ p 4 7 → False :=
  (h 0 2 5 1 7 4 (by decide)).2
theorem c864 : p 0 4 → p 0 2 → p 2 5 → p 1 5 → p 1 7 → p 4 7 → False :=
  (h 0 2 5 1 7 4 (by decide)).1
theorem c865 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 2 5 4 1 7 (by decide)).2
theorem c866 : p 0 7 → p 0 2 → p 2 5 → p 4 5 → p 1 4 → p 1 7 → False :=
  (h 0 2 5 4 1 7 (by decide)).1
theorem c867 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 4 → False :=
  (h 0 2 5 7 1 4 (by decide)).2
theorem c868 : p 0 4 → p 0 2 → p 2 5 → p 5 7 → p 1 7 → p 1 4 → False :=
  (h 0 2 5 7 1 4 (by decide)).1
theorem c869 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 5 → False :=
  (h 0 2 7 1 4 5 (by decide)).2
theorem c870 : p 0 5 → p 0 2 → p 2 7 → p 1 7 → p 1 4 → p 4 5 → False :=
  (h 0 2 7 1 4 5 (by decide)).1
theorem c871 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 5 → ¬ p 4 5 → False :=
  (h 0 2 7 1 5 4 (by decide)).2
theorem c872 : p 0 4 → p 0 2 → p 2 7 → p 1 7 → p 1 5 → p 4 5 → False :=
  (h 0 2 7 1 5 4 (by decide)).1
theorem c873 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 1 4 → ¬ p 1 5 → False :=
  (h 0 2 7 4 1 5 (by decide)).2
theorem c874 : p 0 5 → p 0 2 → p 2 7 → p 4 7 → p 1 4 → p 1 5 → False :=
  (h 0 2 7 4 1 5 (by decide)).1
theorem c875 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 1 5 → ¬ p 1 4 → False :=
  (h 0 2 7 5 1 4 (by decide)).2
theorem c876 : p 0 4 → p 0 2 → p 2 7 → p 5 7 → p 1 5 → p 1 4 → False :=
  (h 0 2 7 5 1 4 (by decide)).1
theorem c877 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 4 1 2 5 7 (by decide)).2
theorem c878 : p 0 7 → p 0 4 → p 1 4 → p 1 2 → p 2 5 → p 5 7 → False :=
  (h 0 4 1 2 5 7 (by decide)).1
theorem c879 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 4 1 2 7 5 (by decide)).2
theorem c880 : p 0 5 → p 0 4 → p 1 4 → p 1 2 → p 2 7 → p 5 7 → False :=
  (h 0 4 1 2 7 5 (by decide)).1
theorem c881 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 4 1 5 2 7 (by decide)).2
theorem c882 : p 0 7 → p 0 4 → p 1 4 → p 1 5 → p 2 5 → p 2 7 → False :=
  (h 0 4 1 5 2 7 (by decide)).1
theorem c883 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 0 4 1 7 2 5 (by decide)).2
theorem c884 : p 0 5 → p 0 4 → p 1 4 → p 1 7 → p 2 7 → p 2 5 → False :=
  (h 0 4 1 7 2 5 (by decide)).1
theorem c885 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 4 2 1 5 7 (by decide)).2
theorem c886 : p 0 7 → p 0 4 → p 2 4 → p 1 2 → p 1 5 → p 5 7 → False :=
  (h 0 4 2 1 5 7 (by decide)).1
theorem c887 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 4 2 1 7 5 (by decide)).2
theorem c888 : p 0 5 → p 0 4 → p 2 4 → p 1 2 → p 1 7 → p 5 7 → False :=
  (h 0 4 2 1 7 5 (by decide)).1
theorem c889 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 4 2 5 1 7 (by decide)).2
theorem c890 : p 0 7 → p 0 4 → p 2 4 → p 2 5 → p 1 5 → p 1 7 → False :=
  (h 0 4 2 5 1 7 (by decide)).1
theorem c891 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 5 → False :=
  (h 0 4 2 7 1 5 (by decide)).2
theorem c892 : p 0 5 → p 0 4 → p 2 4 → p 2 7 → p 1 7 → p 1 5 → False :=
  (h 0 4 2 7 1 5 (by decide)).1
theorem c893 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 4 5 1 2 7 (by decide)).2
theorem c894 : p 0 7 → p 0 4 → p 4 5 → p 1 5 → p 1 2 → p 2 7 → False :=
  (h 0 4 5 1 2 7 (by decide)).1
theorem c895 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 4 5 2 1 7 (by decide)).2
theorem c896 : p 0 7 → p 0 4 → p 4 5 → p 2 5 → p 1 2 → p 1 7 → False :=
  (h 0 4 5 2 1 7 (by decide)).1
theorem c897 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 5 → False :=
  (h 0 4 7 1 2 5 (by decide)).2
theorem c898 : p 0 5 → p 0 4 → p 4 7 → p 1 7 → p 1 2 → p 2 5 → False :=
  (h 0 4 7 1 2 5 (by decide)).1
theorem c899 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 1 2 → ¬ p 1 5 → False :=
  (h 0 4 7 2 1 5 (by decide)).2
theorem c900 : p 0 5 → p 0 4 → p 4 7 → p 2 7 → p 1 2 → p 1 5 → False :=
  (h 0 4 7 2 1 5 (by decide)).1
theorem c901 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 5 1 2 4 7 (by decide)).2
theorem c902 : p 0 7 → p 0 5 → p 1 5 → p 1 2 → p 2 4 → p 4 7 → False :=
  (h 0 5 1 2 4 7 (by decide)).1
theorem c903 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 5 1 4 2 7 (by decide)).2
theorem c904 : p 0 7 → p 0 5 → p 1 5 → p 1 4 → p 2 4 → p 2 7 → False :=
  (h 0 5 1 4 2 7 (by decide)).1
theorem c905 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 5 2 1 4 7 (by decide)).2
theorem c906 : p 0 7 → p 0 5 → p 2 5 → p 1 2 → p 1 4 → p 4 7 → False :=
  (h 0 5 2 1 4 7 (by decide)).1
theorem c907 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 5 2 4 1 7 (by decide)).2
theorem c908 : p 0 7 → p 0 5 → p 2 5 → p 2 4 → p 1 4 → p 1 7 → False :=
  (h 0 5 2 4 1 7 (by decide)).1
theorem c909 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 5 4 1 2 7 (by decide)).2
theorem c910 : p 0 7 → p 0 5 → p 4 5 → p 1 4 → p 1 2 → p 2 7 → False :=
  (h 0 5 4 1 2 7 (by decide)).1
theorem c911 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 5 4 2 1 7 (by decide)).2
theorem c912 : p 0 7 → p 0 5 → p 4 5 → p 2 4 → p 1 2 → p 1 7 → False :=
  (h 0 5 4 2 1 7 (by decide)).1
theorem c913 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 1 2 6 4 7 (by decide)).2
theorem c914 : p 0 7 → p 0 1 → p 1 2 → p 2 6 → p 4 6 → p 4 7 → False :=
  (h 0 1 2 6 4 7 (by decide)).1
theorem c915 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 1 2 7 4 6 (by decide)).2
theorem c916 : p 0 6 → p 0 1 → p 1 2 → p 2 7 → p 4 7 → p 4 6 → False :=
  (h 0 1 2 7 4 6 (by decide)).1
theorem c917 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 1 4 6 2 7 (by decide)).2
theorem c918 : p 0 7 → p 0 1 → p 1 4 → p 4 6 → p 2 6 → p 2 7 → False :=
  (h 0 1 4 6 2 7 (by decide)).1
theorem c919 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 1 4 7 2 6 (by decide)).2
theorem c920 : p 0 6 → p 0 1 → p 1 4 → p 4 7 → p 2 7 → p 2 6 → False :=
  (h 0 1 4 7 2 6 (by decide)).1
theorem c921 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 1 6 2 4 7 (by decide)).2
theorem c922 : p 0 7 → p 0 1 → p 1 6 → p 2 6 → p 2 4 → p 4 7 → False :=
  (h 0 1 6 2 4 7 (by decide)).1
theorem c923 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 0 1 6 2 7 4 (by decide)).2
theorem c924 : p 0 4 → p 0 1 → p 1 6 → p 2 6 → p 2 7 → p 4 7 → False :=
  (h 0 1 6 2 7 4 (by decide)).1
theorem c925 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 1 6 4 2 7 (by decide)).2
theorem c926 : p 0 7 → p 0 1 → p 1 6 → p 4 6 → p 2 4 → p 2 7 → False :=
  (h 0 1 6 4 2 7 (by decide)).1
theorem c927 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 2 7 → False :=
  (h 0 1 6 4 7 2 (by decide)).2
theorem c928 : p 0 2 → p 0 1 → p 1 6 → p 4 6 → p 4 7 → p 2 7 → False :=
  (h 0 1 6 4 7 2 (by decide)).1
theorem c929 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 1 7 2 4 6 (by decide)).2
theorem c930 : p 0 6 → p 0 1 → p 1 7 → p 2 7 → p 2 4 → p 4 6 → False :=
  (h 0 1 7 2 4 6 (by decide)).1
theorem c931 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 0 1 7 2 6 4 (by decide)).2
theorem c932 : p 0 4 → p 0 1 → p 1 7 → p 2 7 → p 2 6 → p 4 6 → False :=
  (h 0 1 7 2 6 4 (by decide)).1
theorem c933 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 1 7 4 2 6 (by decide)).2
theorem c934 : p 0 6 → p 0 1 → p 1 7 → p 4 7 → p 2 4 → p 2 6 → False :=
  (h 0 1 7 4 2 6 (by decide)).1
theorem c935 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 2 6 → False :=
  (h 0 1 7 4 6 2 (by decide)).2
theorem c936 : p 0 2 → p 0 1 → p 1 7 → p 4 7 → p 4 6 → p 2 6 → False :=
  (h 0 1 7 4 6 2 (by decide)).1
theorem c937 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 2 1 6 4 7 (by decide)).2
theorem c938 : p 0 7 → p 0 2 → p 1 2 → p 1 6 → p 4 6 → p 4 7 → False :=
  (h 0 2 1 6 4 7 (by decide)).1
theorem c939 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 2 1 7 4 6 (by decide)).2
theorem c940 : p 0 6 → p 0 2 → p 1 2 → p 1 7 → p 4 7 → p 4 6 → False :=
  (h 0 2 1 7 4 6 (by decide)).1
theorem c941 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 2 4 6 1 7 (by decide)).2
theorem c942 : p 0 7 → p 0 2 → p 2 4 → p 4 6 → p 1 6 → p 1 7 → False :=
  (h 0 2 4 6 1 7 (by decide)).1
theorem c943 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 2 4 7 1 6 (by decide)).2
theorem c944 : p 0 6 → p 0 2 → p 2 4 → p 4 7 → p 1 7 → p 1 6 → False :=
  (h 0 2 4 7 1 6 (by decide)).1
theorem c945 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 2 6 1 4 7 (by decide)).2
theorem c946 : p 0 7 → p 0 2 → p 2 6 → p 1 6 → p 1 4 → p 4 7 → False :=
  (h 0 2 6 1 4 7 (by decide)).1
theorem c947 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 7 → ¬ p 4 7 → False :=
  (h 0 2 6 1 7 4 (by decide)).2
theorem c948 : p 0 4 → p 0 2 → p 2 6 → p 1 6 → p 1 7 → p 4 7 → False :=
  (h 0 2 6 1 7 4 (by decide)).1
theorem c949 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 2 6 4 1 7 (by decide)).2
theorem c950 : p 0 7 → p 0 2 → p 2 6 → p 4 6 → p 1 4 → p 1 7 → False :=
  (h 0 2 6 4 1 7 (by decide)).1
theorem c951 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 2 7 1 4 6 (by decide)).2
theorem c952 : p 0 6 → p 0 2 → p 2 7 → p 1 7 → p 1 4 → p 4 6 → False :=
  (h 0 2 7 1 4 6 (by decide)).1
theorem c953 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → False :=
  (h 0 2 7 1 6 4 (by decide)).2
theorem c954 : p 0 4 → p 0 2 → p 2 7 → p 1 7 → p 1 6 → p 4 6 → False :=
  (h 0 2 7 1 6 4 (by decide)).1
theorem c955 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 2 7 4 1 6 (by decide)).2
theorem c956 : p 0 6 → p 0 2 → p 2 7 → p 4 7 → p 1 4 → p 1 6 → False :=
  (h 0 2 7 4 1 6 (by decide)).1
theorem c957 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 4 1 6 2 7 (by decide)).2
theorem c958 : p 0 7 → p 0 4 → p 1 4 → p 1 6 → p 2 6 → p 2 7 → False :=
  (h 0 4 1 6 2 7 (by decide)).1
theorem c959 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 4 1 7 2 6 (by decide)).2
theorem c960 : p 0 6 → p 0 4 → p 1 4 → p 1 7 → p 2 7 → p 2 6 → False :=
  (h 0 4 1 7 2 6 (by decide)).1
theorem c961 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 4 2 6 1 7 (by decide)).2
theorem c962 : p 0 7 → p 0 4 → p 2 4 → p 2 6 → p 1 6 → p 1 7 → False :=
  (h 0 4 2 6 1 7 (by decide)).1
theorem c963 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 4 2 7 1 6 (by decide)).2
theorem c964 : p 0 6 → p 0 4 → p 2 4 → p 2 7 → p 1 7 → p 1 6 → False :=
  (h 0 4 2 7 1 6 (by decide)).1
theorem c965 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 4 6 1 2 7 (by decide)).2
theorem c966 : p 0 7 → p 0 4 → p 4 6 → p 1 6 → p 1 2 → p 2 7 → False :=
  (h 0 4 6 1 2 7 (by decide)).1
theorem c967 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 4 6 2 1 7 (by decide)).2
theorem c968 : p 0 7 → p 0 4 → p 4 6 → p 2 6 → p 1 2 → p 1 7 → False :=
  (h 0 4 6 2 1 7 (by decide)).1
theorem c969 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 4 7 1 2 6 (by decide)).2
theorem c970 : p 0 6 → p 0 4 → p 4 7 → p 1 7 → p 1 2 → p 2 6 → False :=
  (h 0 4 7 1 2 6 (by decide)).1
theorem c971 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 4 7 2 1 6 (by decide)).2
theorem c972 : p 0 6 → p 0 4 → p 4 7 → p 2 7 → p 1 2 → p 1 6 → False :=
  (h 0 4 7 2 1 6 (by decide)).1
theorem c973 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 6 1 2 4 7 (by decide)).2
theorem c974 : p 0 7 → p 0 6 → p 1 6 → p 1 2 → p 2 4 → p 4 7 → False :=
  (h 0 6 1 2 4 7 (by decide)).1
theorem c975 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 6 1 4 2 7 (by decide)).2
theorem c976 : p 0 7 → p 0 6 → p 1 6 → p 1 4 → p 2 4 → p 2 7 → False :=
  (h 0 6 1 4 2 7 (by decide)).1
theorem c977 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 6 2 1 4 7 (by decide)).2
theorem c978 : p 0 7 → p 0 6 → p 2 6 → p 1 2 → p 1 4 → p 4 7 → False :=
  (h 0 6 2 1 4 7 (by decide)).1
theorem c979 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 6 2 4 1 7 (by decide)).2
theorem c980 : p 0 7 → p 0 6 → p 2 6 → p 2 4 → p 1 4 → p 1 7 → False :=
  (h 0 6 2 4 1 7 (by decide)).1
theorem c981 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 6 4 1 2 7 (by decide)).2
theorem c982 : p 0 7 → p 0 6 → p 4 6 → p 1 4 → p 1 2 → p 2 7 → False :=
  (h 0 6 4 1 2 7 (by decide)).1
theorem c983 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 6 4 2 1 7 (by decide)).2
theorem c984 : p 0 7 → p 0 6 → p 4 6 → p 2 4 → p 1 2 → p 1 7 → False :=
  (h 0 6 4 2 1 7 (by decide)).1
theorem c985 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 1 2 6 5 7 (by decide)).2
theorem c986 : p 0 7 → p 0 1 → p 1 2 → p 2 6 → p 5 6 → p 5 7 → False :=
  (h 0 1 2 6 5 7 (by decide)).1
theorem c987 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 1 2 7 5 6 (by decide)).2
theorem c988 : p 0 6 → p 0 1 → p 1 2 → p 2 7 → p 5 7 → p 5 6 → False :=
  (h 0 1 2 7 5 6 (by decide)).1
theorem c989 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 1 5 6 2 7 (by decide)).2
theorem c990 : p 0 7 → p 0 1 → p 1 5 → p 5 6 → p 2 6 → p 2 7 → False :=
  (h 0 1 5 6 2 7 (by decide)).1
theorem c991 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 1 5 7 2 6 (by decide)).2
theorem c992 : p 0 6 → p 0 1 → p 1 5 → p 5 7 → p 2 7 → p 2 6 → False :=
  (h 0 1 5 7 2 6 (by decide)).1
theorem c993 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 1 6 2 5 7 (by decide)).2
theorem c994 : p 0 7 → p 0 1 → p 1 6 → p 2 6 → p 2 5 → p 5 7 → False :=
  (h 0 1 6 2 5 7 (by decide)).1
theorem c995 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 1 6 2 7 5 (by decide)).2
theorem c996 : p 0 5 → p 0 1 → p 1 6 → p 2 6 → p 2 7 → p 5 7 → False :=
  (h 0 1 6 2 7 5 (by decide)).1
theorem c997 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 1 6 5 2 7 (by decide)).2
theorem c998 : p 0 7 → p 0 1 → p 1 6 → p 5 6 → p 2 5 → p 2 7 → False :=
  (h 0 1 6 5 2 7 (by decide)).1
theorem c999 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 2 7 → False :=
  (h 0 1 6 5 7 2 (by decide)).2
theorem c1000 : p 0 2 → p 0 1 → p 1 6 → p 5 6 → p 5 7 → p 2 7 → False :=
  (h 0 1 6 5 7 2 (by decide)).1
theorem c1001 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 1 7 2 5 6 (by decide)).2
theorem c1002 : p 0 6 → p 0 1 → p 1 7 → p 2 7 → p 2 5 → p 5 6 → False :=
  (h 0 1 7 2 5 6 (by decide)).1
theorem c1003 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 1 7 2 6 5 (by decide)).2
theorem c1004 : p 0 5 → p 0 1 → p 1 7 → p 2 7 → p 2 6 → p 5 6 → False :=
  (h 0 1 7 2 6 5 (by decide)).1
theorem c1005 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 1 7 5 2 6 (by decide)).2
end A5.SixCert
