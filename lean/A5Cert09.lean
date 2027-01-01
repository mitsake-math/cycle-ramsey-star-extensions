import A5Cert08
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c1806 : p 0 7 → p 0 4 → p 4 6 → p 2 6 → p 2 3 → p 3 7 → False :=
  (h 0 4 6 2 3 7 (by decide)).1
theorem c1807 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 4 6 3 2 7 (by decide)).2
theorem c1808 : p 0 7 → p 0 4 → p 4 6 → p 3 6 → p 2 3 → p 2 7 → False :=
  (h 0 4 6 3 2 7 (by decide)).1
theorem c1809 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 4 7 2 3 6 (by decide)).2
theorem c1810 : p 0 6 → p 0 4 → p 4 7 → p 2 7 → p 2 3 → p 3 6 → False :=
  (h 0 4 7 2 3 6 (by decide)).1
theorem c1811 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 4 7 3 2 6 (by decide)).2
theorem c1812 : p 0 6 → p 0 4 → p 4 7 → p 3 7 → p 2 3 → p 2 6 → False :=
  (h 0 4 7 3 2 6 (by decide)).1
theorem c1813 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 6 2 3 4 7 (by decide)).2
theorem c1814 : p 0 7 → p 0 6 → p 2 6 → p 2 3 → p 3 4 → p 4 7 → False :=
  (h 0 6 2 3 4 7 (by decide)).1
theorem c1815 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 6 2 4 3 7 (by decide)).2
theorem c1816 : p 0 7 → p 0 6 → p 2 6 → p 2 4 → p 3 4 → p 3 7 → False :=
  (h 0 6 2 4 3 7 (by decide)).1
theorem c1817 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 6 3 2 4 7 (by decide)).2
theorem c1818 : p 0 7 → p 0 6 → p 3 6 → p 2 3 → p 2 4 → p 4 7 → False :=
  (h 0 6 3 2 4 7 (by decide)).1
theorem c1819 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 6 3 4 2 7 (by decide)).2
theorem c1820 : p 0 7 → p 0 6 → p 3 6 → p 3 4 → p 2 4 → p 2 7 → False :=
  (h 0 6 3 4 2 7 (by decide)).1
theorem c1821 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 6 4 2 3 7 (by decide)).2
theorem c1822 : p 0 7 → p 0 6 → p 4 6 → p 2 4 → p 2 3 → p 3 7 → False :=
  (h 0 6 4 2 3 7 (by decide)).1
theorem c1823 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 6 4 3 2 7 (by decide)).2
theorem c1824 : p 0 7 → p 0 6 → p 4 6 → p 3 4 → p 2 3 → p 2 7 → False :=
  (h 0 6 4 3 2 7 (by decide)).1
theorem c1825 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 2 3 6 5 7 (by decide)).2
theorem c1826 : p 0 7 → p 0 2 → p 2 3 → p 3 6 → p 5 6 → p 5 7 → False :=
  (h 0 2 3 6 5 7 (by decide)).1
theorem c1827 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 2 3 7 5 6 (by decide)).2
theorem c1828 : p 0 6 → p 0 2 → p 2 3 → p 3 7 → p 5 7 → p 5 6 → False :=
  (h 0 2 3 7 5 6 (by decide)).1
theorem c1829 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 2 5 6 3 7 (by decide)).2
theorem c1830 : p 0 7 → p 0 2 → p 2 5 → p 5 6 → p 3 6 → p 3 7 → False :=
  (h 0 2 5 6 3 7 (by decide)).1
theorem c1831 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 2 5 7 3 6 (by decide)).2
theorem c1832 : p 0 6 → p 0 2 → p 2 5 → p 5 7 → p 3 7 → p 3 6 → False :=
  (h 0 2 5 7 3 6 (by decide)).1
theorem c1833 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 2 6 3 5 7 (by decide)).2
theorem c1834 : p 0 7 → p 0 2 → p 2 6 → p 3 6 → p 3 5 → p 5 7 → False :=
  (h 0 2 6 3 5 7 (by decide)).1
theorem c1835 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 2 6 3 7 5 (by decide)).2
theorem c1836 : p 0 5 → p 0 2 → p 2 6 → p 3 6 → p 3 7 → p 5 7 → False :=
  (h 0 2 6 3 7 5 (by decide)).1
theorem c1837 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 2 6 5 3 7 (by decide)).2
theorem c1838 : p 0 7 → p 0 2 → p 2 6 → p 5 6 → p 3 5 → p 3 7 → False :=
  (h 0 2 6 5 3 7 (by decide)).1
theorem c1839 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 0 2 6 5 7 3 (by decide)).2
theorem c1840 : p 0 3 → p 0 2 → p 2 6 → p 5 6 → p 5 7 → p 3 7 → False :=
  (h 0 2 6 5 7 3 (by decide)).1
theorem c1841 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 2 7 3 5 6 (by decide)).2
theorem c1842 : p 0 6 → p 0 2 → p 2 7 → p 3 7 → p 3 5 → p 5 6 → False :=
  (h 0 2 7 3 5 6 (by decide)).1
theorem c1843 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 2 7 3 6 5 (by decide)).2
theorem c1844 : p 0 5 → p 0 2 → p 2 7 → p 3 7 → p 3 6 → p 5 6 → False :=
  (h 0 2 7 3 6 5 (by decide)).1
theorem c1845 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 2 7 5 3 6 (by decide)).2
theorem c1846 : p 0 6 → p 0 2 → p 2 7 → p 5 7 → p 3 5 → p 3 6 → False :=
  (h 0 2 7 5 3 6 (by decide)).1
theorem c1847 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 0 2 7 5 6 3 (by decide)).2
theorem c1848 : p 0 3 → p 0 2 → p 2 7 → p 5 7 → p 5 6 → p 3 6 → False :=
  (h 0 2 7 5 6 3 (by decide)).1
theorem c1849 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 3 2 6 5 7 (by decide)).2
theorem c1850 : p 0 7 → p 0 3 → p 2 3 → p 2 6 → p 5 6 → p 5 7 → False :=
  (h 0 3 2 6 5 7 (by decide)).1
theorem c1851 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 3 2 7 5 6 (by decide)).2
theorem c1852 : p 0 6 → p 0 3 → p 2 3 → p 2 7 → p 5 7 → p 5 6 → False :=
  (h 0 3 2 7 5 6 (by decide)).1
theorem c1853 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 3 5 6 2 7 (by decide)).2
theorem c1854 : p 0 7 → p 0 3 → p 3 5 → p 5 6 → p 2 6 → p 2 7 → False :=
  (h 0 3 5 6 2 7 (by decide)).1
theorem c1855 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 3 5 7 2 6 (by decide)).2
theorem c1856 : p 0 6 → p 0 3 → p 3 5 → p 5 7 → p 2 7 → p 2 6 → False :=
  (h 0 3 5 7 2 6 (by decide)).1
theorem c1857 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 3 6 2 5 7 (by decide)).2
theorem c1858 : p 0 7 → p 0 3 → p 3 6 → p 2 6 → p 2 5 → p 5 7 → False :=
  (h 0 3 6 2 5 7 (by decide)).1
theorem c1859 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 3 6 2 7 5 (by decide)).2
theorem c1860 : p 0 5 → p 0 3 → p 3 6 → p 2 6 → p 2 7 → p 5 7 → False :=
  (h 0 3 6 2 7 5 (by decide)).1
theorem c1861 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 3 6 5 2 7 (by decide)).2
theorem c1862 : p 0 7 → p 0 3 → p 3 6 → p 5 6 → p 2 5 → p 2 7 → False :=
  (h 0 3 6 5 2 7 (by decide)).1
theorem c1863 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 3 7 2 5 6 (by decide)).2
theorem c1864 : p 0 6 → p 0 3 → p 3 7 → p 2 7 → p 2 5 → p 5 6 → False :=
  (h 0 3 7 2 5 6 (by decide)).1
theorem c1865 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 3 7 2 6 5 (by decide)).2
theorem c1866 : p 0 5 → p 0 3 → p 3 7 → p 2 7 → p 2 6 → p 5 6 → False :=
  (h 0 3 7 2 6 5 (by decide)).1
theorem c1867 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 3 7 5 2 6 (by decide)).2
theorem c1868 : p 0 6 → p 0 3 → p 3 7 → p 5 7 → p 2 5 → p 2 6 → False :=
  (h 0 3 7 5 2 6 (by decide)).1
theorem c1869 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 5 2 6 3 7 (by decide)).2
theorem c1870 : p 0 7 → p 0 5 → p 2 5 → p 2 6 → p 3 6 → p 3 7 → False :=
  (h 0 5 2 6 3 7 (by decide)).1
theorem c1871 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 5 2 7 3 6 (by decide)).2
theorem c1872 : p 0 6 → p 0 5 → p 2 5 → p 2 7 → p 3 7 → p 3 6 → False :=
  (h 0 5 2 7 3 6 (by decide)).1
theorem c1873 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 5 3 6 2 7 (by decide)).2
theorem c1874 : p 0 7 → p 0 5 → p 3 5 → p 3 6 → p 2 6 → p 2 7 → False :=
  (h 0 5 3 6 2 7 (by decide)).1
theorem c1875 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 5 3 7 2 6 (by decide)).2
theorem c1876 : p 0 6 → p 0 5 → p 3 5 → p 3 7 → p 2 7 → p 2 6 → False :=
  (h 0 5 3 7 2 6 (by decide)).1
theorem c1877 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 5 6 2 3 7 (by decide)).2
theorem c1878 : p 0 7 → p 0 5 → p 5 6 → p 2 6 → p 2 3 → p 3 7 → False :=
  (h 0 5 6 2 3 7 (by decide)).1
theorem c1879 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 5 6 3 2 7 (by decide)).2
theorem c1880 : p 0 7 → p 0 5 → p 5 6 → p 3 6 → p 2 3 → p 2 7 → False :=
  (h 0 5 6 3 2 7 (by decide)).1
theorem c1881 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 5 7 2 3 6 (by decide)).2
theorem c1882 : p 0 6 → p 0 5 → p 5 7 → p 2 7 → p 2 3 → p 3 6 → False :=
  (h 0 5 7 2 3 6 (by decide)).1
theorem c1883 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 5 7 3 2 6 (by decide)).2
theorem c1884 : p 0 6 → p 0 5 → p 5 7 → p 3 7 → p 2 3 → p 2 6 → False :=
  (h 0 5 7 3 2 6 (by decide)).1
theorem c1885 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 6 2 3 5 7 (by decide)).2
theorem c1886 : p 0 7 → p 0 6 → p 2 6 → p 2 3 → p 3 5 → p 5 7 → False :=
  (h 0 6 2 3 5 7 (by decide)).1
theorem c1887 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 6 2 5 3 7 (by decide)).2
theorem c1888 : p 0 7 → p 0 6 → p 2 6 → p 2 5 → p 3 5 → p 3 7 → False :=
  (h 0 6 2 5 3 7 (by decide)).1
theorem c1889 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 6 3 2 5 7 (by decide)).2
theorem c1890 : p 0 7 → p 0 6 → p 3 6 → p 2 3 → p 2 5 → p 5 7 → False :=
  (h 0 6 3 2 5 7 (by decide)).1
theorem c1891 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 6 3 5 2 7 (by decide)).2
theorem c1892 : p 0 7 → p 0 6 → p 3 6 → p 3 5 → p 2 5 → p 2 7 → False :=
  (h 0 6 3 5 2 7 (by decide)).1
theorem c1893 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 6 5 2 3 7 (by decide)).2
theorem c1894 : p 0 7 → p 0 6 → p 5 6 → p 2 5 → p 2 3 → p 3 7 → False :=
  (h 0 6 5 2 3 7 (by decide)).1
theorem c1895 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 6 5 3 2 7 (by decide)).2
theorem c1896 : p 0 7 → p 0 6 → p 5 6 → p 3 5 → p 2 3 → p 2 7 → False :=
  (h 0 6 5 3 2 7 (by decide)).1
theorem c1897 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 2 4 6 5 7 (by decide)).2
theorem c1898 : p 0 7 → p 0 2 → p 2 4 → p 4 6 → p 5 6 → p 5 7 → False :=
  (h 0 2 4 6 5 7 (by decide)).1
theorem c1899 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 2 4 7 5 6 (by decide)).2
theorem c1900 : p 0 6 → p 0 2 → p 2 4 → p 4 7 → p 5 7 → p 5 6 → False :=
  (h 0 2 4 7 5 6 (by decide)).1
theorem c1901 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 2 5 6 4 7 (by decide)).2
theorem c1902 : p 0 7 → p 0 2 → p 2 5 → p 5 6 → p 4 6 → p 4 7 → False :=
  (h 0 2 5 6 4 7 (by decide)).1
theorem c1903 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 2 5 7 4 6 (by decide)).2
theorem c1904 : p 0 6 → p 0 2 → p 2 5 → p 5 7 → p 4 7 → p 4 6 → False :=
  (h 0 2 5 7 4 6 (by decide)).1
theorem c1905 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 2 6 4 5 7 (by decide)).2
theorem c1906 : p 0 7 → p 0 2 → p 2 6 → p 4 6 → p 4 5 → p 5 7 → False :=
  (h 0 2 6 4 5 7 (by decide)).1
theorem c1907 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 2 6 4 7 5 (by decide)).2
theorem c1908 : p 0 5 → p 0 2 → p 2 6 → p 4 6 → p 4 7 → p 5 7 → False :=
  (h 0 2 6 4 7 5 (by decide)).1
theorem c1909 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 2 6 5 4 7 (by decide)).2
theorem c1910 : p 0 7 → p 0 2 → p 2 6 → p 5 6 → p 4 5 → p 4 7 → False :=
  (h 0 2 6 5 4 7 (by decide)).1
theorem c1911 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 2 6 5 7 4 (by decide)).2
theorem c1912 : p 0 4 → p 0 2 → p 2 6 → p 5 6 → p 5 7 → p 4 7 → False :=
  (h 0 2 6 5 7 4 (by decide)).1
theorem c1913 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 2 7 4 5 6 (by decide)).2
theorem c1914 : p 0 6 → p 0 2 → p 2 7 → p 4 7 → p 4 5 → p 5 6 → False :=
  (h 0 2 7 4 5 6 (by decide)).1
theorem c1915 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 2 7 4 6 5 (by decide)).2
theorem c1916 : p 0 5 → p 0 2 → p 2 7 → p 4 7 → p 4 6 → p 5 6 → False :=
  (h 0 2 7 4 6 5 (by decide)).1
theorem c1917 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 2 7 5 4 6 (by decide)).2
theorem c1918 : p 0 6 → p 0 2 → p 2 7 → p 5 7 → p 4 5 → p 4 6 → False :=
  (h 0 2 7 5 4 6 (by decide)).1
theorem c1919 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 2 7 5 6 4 (by decide)).2
theorem c1920 : p 0 4 → p 0 2 → p 2 7 → p 5 7 → p 5 6 → p 4 6 → False :=
  (h 0 2 7 5 6 4 (by decide)).1
theorem c1921 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 4 2 6 5 7 (by decide)).2
theorem c1922 : p 0 7 → p 0 4 → p 2 4 → p 2 6 → p 5 6 → p 5 7 → False :=
  (h 0 4 2 6 5 7 (by decide)).1
theorem c1923 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 4 2 7 5 6 (by decide)).2
theorem c1924 : p 0 6 → p 0 4 → p 2 4 → p 2 7 → p 5 7 → p 5 6 → False :=
  (h 0 4 2 7 5 6 (by decide)).1
theorem c1925 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 4 5 6 2 7 (by decide)).2
theorem c1926 : p 0 7 → p 0 4 → p 4 5 → p 5 6 → p 2 6 → p 2 7 → False :=
  (h 0 4 5 6 2 7 (by decide)).1
theorem c1927 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 4 5 7 2 6 (by decide)).2
theorem c1928 : p 0 6 → p 0 4 → p 4 5 → p 5 7 → p 2 7 → p 2 6 → False :=
  (h 0 4 5 7 2 6 (by decide)).1
theorem c1929 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 4 6 2 5 7 (by decide)).2
theorem c1930 : p 0 7 → p 0 4 → p 4 6 → p 2 6 → p 2 5 → p 5 7 → False :=
  (h 0 4 6 2 5 7 (by decide)).1
theorem c1931 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 4 6 2 7 5 (by decide)).2
theorem c1932 : p 0 5 → p 0 4 → p 4 6 → p 2 6 → p 2 7 → p 5 7 → False :=
  (h 0 4 6 2 7 5 (by decide)).1
theorem c1933 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 4 6 5 2 7 (by decide)).2
theorem c1934 : p 0 7 → p 0 4 → p 4 6 → p 5 6 → p 2 5 → p 2 7 → False :=
  (h 0 4 6 5 2 7 (by decide)).1
theorem c1935 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 4 7 2 5 6 (by decide)).2
theorem c1936 : p 0 6 → p 0 4 → p 4 7 → p 2 7 → p 2 5 → p 5 6 → False :=
  (h 0 4 7 2 5 6 (by decide)).1
theorem c1937 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 4 7 2 6 5 (by decide)).2
theorem c1938 : p 0 5 → p 0 4 → p 4 7 → p 2 7 → p 2 6 → p 5 6 → False :=
  (h 0 4 7 2 6 5 (by decide)).1
theorem c1939 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 4 7 5 2 6 (by decide)).2
theorem c1940 : p 0 6 → p 0 4 → p 4 7 → p 5 7 → p 2 5 → p 2 6 → False :=
  (h 0 4 7 5 2 6 (by decide)).1
theorem c1941 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 5 2 6 4 7 (by decide)).2
theorem c1942 : p 0 7 → p 0 5 → p 2 5 → p 2 6 → p 4 6 → p 4 7 → False :=
  (h 0 5 2 6 4 7 (by decide)).1
theorem c1943 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 5 2 7 4 6 (by decide)).2
theorem c1944 : p 0 6 → p 0 5 → p 2 5 → p 2 7 → p 4 7 → p 4 6 → False :=
  (h 0 5 2 7 4 6 (by decide)).1
theorem c1945 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 5 4 6 2 7 (by decide)).2
theorem c1946 : p 0 7 → p 0 5 → p 4 5 → p 4 6 → p 2 6 → p 2 7 → False :=
  (h 0 5 4 6 2 7 (by decide)).1
theorem c1947 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 5 4 7 2 6 (by decide)).2
theorem c1948 : p 0 6 → p 0 5 → p 4 5 → p 4 7 → p 2 7 → p 2 6 → False :=
  (h 0 5 4 7 2 6 (by decide)).1
theorem c1949 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 5 6 2 4 7 (by decide)).2
theorem c1950 : p 0 7 → p 0 5 → p 5 6 → p 2 6 → p 2 4 → p 4 7 → False :=
  (h 0 5 6 2 4 7 (by decide)).1
theorem c1951 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 5 6 4 2 7 (by decide)).2
theorem c1952 : p 0 7 → p 0 5 → p 5 6 → p 4 6 → p 2 4 → p 2 7 → False :=
  (h 0 5 6 4 2 7 (by decide)).1
theorem c1953 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 5 7 2 4 6 (by decide)).2
theorem c1954 : p 0 6 → p 0 5 → p 5 7 → p 2 7 → p 2 4 → p 4 6 → False :=
  (h 0 5 7 2 4 6 (by decide)).1
theorem c1955 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 5 7 4 2 6 (by decide)).2
theorem c1956 : p 0 6 → p 0 5 → p 5 7 → p 4 7 → p 2 4 → p 2 6 → False :=
  (h 0 5 7 4 2 6 (by decide)).1
theorem c1957 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 6 2 4 5 7 (by decide)).2
theorem c1958 : p 0 7 → p 0 6 → p 2 6 → p 2 4 → p 4 5 → p 5 7 → False :=
  (h 0 6 2 4 5 7 (by decide)).1
theorem c1959 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 6 2 5 4 7 (by decide)).2
theorem c1960 : p 0 7 → p 0 6 → p 2 6 → p 2 5 → p 4 5 → p 4 7 → False :=
  (h 0 6 2 5 4 7 (by decide)).1
theorem c1961 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 6 4 2 5 7 (by decide)).2
theorem c1962 : p 0 7 → p 0 6 → p 4 6 → p 2 4 → p 2 5 → p 5 7 → False :=
  (h 0 6 4 2 5 7 (by decide)).1
theorem c1963 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 6 4 5 2 7 (by decide)).2
theorem c1964 : p 0 7 → p 0 6 → p 4 6 → p 4 5 → p 2 5 → p 2 7 → False :=
  (h 0 6 4 5 2 7 (by decide)).1
theorem c1965 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 6 5 2 4 7 (by decide)).2
theorem c1966 : p 0 7 → p 0 6 → p 5 6 → p 2 5 → p 2 4 → p 4 7 → False :=
  (h 0 6 5 2 4 7 (by decide)).1
theorem c1967 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 6 5 4 2 7 (by decide)).2
theorem c1968 : p 0 7 → p 0 6 → p 5 6 → p 4 5 → p 2 4 → p 2 7 → False :=
  (h 0 6 5 4 2 7 (by decide)).1
theorem c1969 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 3 4 6 5 7 (by decide)).2
theorem c1970 : p 0 7 → p 0 3 → p 3 4 → p 4 6 → p 5 6 → p 5 7 → False :=
  (h 0 3 4 6 5 7 (by decide)).1
theorem c1971 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 3 4 7 5 6 (by decide)).2
theorem c1972 : p 0 6 → p 0 3 → p 3 4 → p 4 7 → p 5 7 → p 5 6 → False :=
  (h 0 3 4 7 5 6 (by decide)).1
theorem c1973 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 3 5 6 4 7 (by decide)).2
theorem c1974 : p 0 7 → p 0 3 → p 3 5 → p 5 6 → p 4 6 → p 4 7 → False :=
  (h 0 3 5 6 4 7 (by decide)).1
theorem c1975 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 3 5 7 4 6 (by decide)).2
theorem c1976 : p 0 6 → p 0 3 → p 3 5 → p 5 7 → p 4 7 → p 4 6 → False :=
  (h 0 3 5 7 4 6 (by decide)).1
theorem c1977 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 3 6 4 5 7 (by decide)).2
theorem c1978 : p 0 7 → p 0 3 → p 3 6 → p 4 6 → p 4 5 → p 5 7 → False :=
  (h 0 3 6 4 5 7 (by decide)).1
theorem c1979 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 3 6 4 7 5 (by decide)).2
theorem c1980 : p 0 5 → p 0 3 → p 3 6 → p 4 6 → p 4 7 → p 5 7 → False :=
  (h 0 3 6 4 7 5 (by decide)).1
theorem c1981 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 3 6 5 4 7 (by decide)).2
theorem c1982 : p 0 7 → p 0 3 → p 3 6 → p 5 6 → p 4 5 → p 4 7 → False :=
  (h 0 3 6 5 4 7 (by decide)).1
theorem c1983 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 3 6 5 7 4 (by decide)).2
theorem c1984 : p 0 4 → p 0 3 → p 3 6 → p 5 6 → p 5 7 → p 4 7 → False :=
  (h 0 3 6 5 7 4 (by decide)).1
theorem c1985 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 3 7 4 5 6 (by decide)).2
theorem c1986 : p 0 6 → p 0 3 → p 3 7 → p 4 7 → p 4 5 → p 5 6 → False :=
  (h 0 3 7 4 5 6 (by decide)).1
theorem c1987 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 3 7 4 6 5 (by decide)).2
theorem c1988 : p 0 5 → p 0 3 → p 3 7 → p 4 7 → p 4 6 → p 5 6 → False :=
  (h 0 3 7 4 6 5 (by decide)).1
theorem c1989 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 3 7 5 4 6 (by decide)).2
theorem c1990 : p 0 6 → p 0 3 → p 3 7 → p 5 7 → p 4 5 → p 4 6 → False :=
  (h 0 3 7 5 4 6 (by decide)).1
theorem c1991 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 3 7 5 6 4 (by decide)).2
theorem c1992 : p 0 4 → p 0 3 → p 3 7 → p 5 7 → p 5 6 → p 4 6 → False :=
  (h 0 3 7 5 6 4 (by decide)).1
theorem c1993 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 4 3 6 5 7 (by decide)).2
theorem c1994 : p 0 7 → p 0 4 → p 3 4 → p 3 6 → p 5 6 → p 5 7 → False :=
  (h 0 4 3 6 5 7 (by decide)).1
theorem c1995 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 4 3 7 5 6 (by decide)).2
theorem c1996 : p 0 6 → p 0 4 → p 3 4 → p 3 7 → p 5 7 → p 5 6 → False :=
  (h 0 4 3 7 5 6 (by decide)).1
theorem c1997 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 4 5 6 3 7 (by decide)).2
theorem c1998 : p 0 7 → p 0 4 → p 4 5 → p 5 6 → p 3 6 → p 3 7 → False :=
  (h 0 4 5 6 3 7 (by decide)).1
theorem c1999 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 4 5 7 3 6 (by decide)).2
theorem c2000 : p 0 6 → p 0 4 → p 4 5 → p 5 7 → p 3 7 → p 3 6 → False :=
  (h 0 4 5 7 3 6 (by decide)).1
theorem c2001 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 4 6 3 5 7 (by decide)).2
theorem c2002 : p 0 7 → p 0 4 → p 4 6 → p 3 6 → p 3 5 → p 5 7 → False :=
  (h 0 4 6 3 5 7 (by decide)).1
theorem c2003 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 4 6 3 7 5 (by decide)).2
theorem c2004 : p 0 5 → p 0 4 → p 4 6 → p 3 6 → p 3 7 → p 5 7 → False :=
  (h 0 4 6 3 7 5 (by decide)).1
theorem c2005 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 4 6 5 3 7 (by decide)).2
end A5.SixCert
