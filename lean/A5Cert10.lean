import A5Cert09
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c2006 : p 0 7 → p 0 4 → p 4 6 → p 5 6 → p 3 5 → p 3 7 → False :=
  (h 0 4 6 5 3 7 (by decide)).1
theorem c2007 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 4 7 3 5 6 (by decide)).2
theorem c2008 : p 0 6 → p 0 4 → p 4 7 → p 3 7 → p 3 5 → p 5 6 → False :=
  (h 0 4 7 3 5 6 (by decide)).1
theorem c2009 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 4 7 3 6 5 (by decide)).2
theorem c2010 : p 0 5 → p 0 4 → p 4 7 → p 3 7 → p 3 6 → p 5 6 → False :=
  (h 0 4 7 3 6 5 (by decide)).1
theorem c2011 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 4 7 5 3 6 (by decide)).2
theorem c2012 : p 0 6 → p 0 4 → p 4 7 → p 5 7 → p 3 5 → p 3 6 → False :=
  (h 0 4 7 5 3 6 (by decide)).1
theorem c2013 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 5 3 6 4 7 (by decide)).2
theorem c2014 : p 0 7 → p 0 5 → p 3 5 → p 3 6 → p 4 6 → p 4 7 → False :=
  (h 0 5 3 6 4 7 (by decide)).1
theorem c2015 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 5 3 7 4 6 (by decide)).2
theorem c2016 : p 0 6 → p 0 5 → p 3 5 → p 3 7 → p 4 7 → p 4 6 → False :=
  (h 0 5 3 7 4 6 (by decide)).1
theorem c2017 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 5 4 6 3 7 (by decide)).2
theorem c2018 : p 0 7 → p 0 5 → p 4 5 → p 4 6 → p 3 6 → p 3 7 → False :=
  (h 0 5 4 6 3 7 (by decide)).1
theorem c2019 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 5 4 7 3 6 (by decide)).2
theorem c2020 : p 0 6 → p 0 5 → p 4 5 → p 4 7 → p 3 7 → p 3 6 → False :=
  (h 0 5 4 7 3 6 (by decide)).1
theorem c2021 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 5 6 3 4 7 (by decide)).2
theorem c2022 : p 0 7 → p 0 5 → p 5 6 → p 3 6 → p 3 4 → p 4 7 → False :=
  (h 0 5 6 3 4 7 (by decide)).1
theorem c2023 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 5 6 4 3 7 (by decide)).2
theorem c2024 : p 0 7 → p 0 5 → p 5 6 → p 4 6 → p 3 4 → p 3 7 → False :=
  (h 0 5 6 4 3 7 (by decide)).1
theorem c2025 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 5 7 3 4 6 (by decide)).2
theorem c2026 : p 0 6 → p 0 5 → p 5 7 → p 3 7 → p 3 4 → p 4 6 → False :=
  (h 0 5 7 3 4 6 (by decide)).1
theorem c2027 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 5 7 4 3 6 (by decide)).2
theorem c2028 : p 0 6 → p 0 5 → p 5 7 → p 4 7 → p 3 4 → p 3 6 → False :=
  (h 0 5 7 4 3 6 (by decide)).1
theorem c2029 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 6 3 4 5 7 (by decide)).2
theorem c2030 : p 0 7 → p 0 6 → p 3 6 → p 3 4 → p 4 5 → p 5 7 → False :=
  (h 0 6 3 4 5 7 (by decide)).1
theorem c2031 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 6 3 5 4 7 (by decide)).2
theorem c2032 : p 0 7 → p 0 6 → p 3 6 → p 3 5 → p 4 5 → p 4 7 → False :=
  (h 0 6 3 5 4 7 (by decide)).1
theorem c2033 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 6 4 3 5 7 (by decide)).2
theorem c2034 : p 0 7 → p 0 6 → p 4 6 → p 3 4 → p 3 5 → p 5 7 → False :=
  (h 0 6 4 3 5 7 (by decide)).1
theorem c2035 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 6 4 5 3 7 (by decide)).2
theorem c2036 : p 0 7 → p 0 6 → p 4 6 → p 4 5 → p 3 5 → p 3 7 → False :=
  (h 0 6 4 5 3 7 (by decide)).1
theorem c2037 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 6 5 3 4 7 (by decide)).2
theorem c2038 : p 0 7 → p 0 6 → p 5 6 → p 3 5 → p 3 4 → p 4 7 → False :=
  (h 0 6 5 3 4 7 (by decide)).1
theorem c2039 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 6 5 4 3 7 (by decide)).2
theorem c2040 : p 0 7 → p 0 6 → p 5 6 → p 4 5 → p 3 4 → p 3 7 → False :=
  (h 0 6 5 4 3 7 (by decide)).1
theorem c2041 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 1 2 3 4 5 6 (by decide)).2
theorem c2042 : p 1 6 → p 1 2 → p 2 3 → p 3 4 → p 4 5 → p 5 6 → False :=
  (h 1 2 3 4 5 6 (by decide)).1
theorem c2043 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 1 2 3 4 6 5 (by decide)).2
theorem c2044 : p 1 5 → p 1 2 → p 2 3 → p 3 4 → p 4 6 → p 5 6 → False :=
  (h 1 2 3 4 6 5 (by decide)).1
theorem c2045 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 1 2 3 5 4 6 (by decide)).2
theorem c2046 : p 1 6 → p 1 2 → p 2 3 → p 3 5 → p 4 5 → p 4 6 → False :=
  (h 1 2 3 5 4 6 (by decide)).1
theorem c2047 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 1 2 3 5 6 4 (by decide)).2
theorem c2048 : p 1 4 → p 1 2 → p 2 3 → p 3 5 → p 5 6 → p 4 6 → False :=
  (h 1 2 3 5 6 4 (by decide)).1
theorem c2049 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 1 2 3 6 4 5 (by decide)).2
theorem c2050 : p 1 5 → p 1 2 → p 2 3 → p 3 6 → p 4 6 → p 4 5 → False :=
  (h 1 2 3 6 4 5 (by decide)).1
theorem c2051 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 1 2 3 6 5 4 (by decide)).2
theorem c2052 : p 1 4 → p 1 2 → p 2 3 → p 3 6 → p 5 6 → p 4 5 → False :=
  (h 1 2 3 6 5 4 (by decide)).1
theorem c2053 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 1 2 4 3 5 6 (by decide)).2
theorem c2054 : p 1 6 → p 1 2 → p 2 4 → p 3 4 → p 3 5 → p 5 6 → False :=
  (h 1 2 4 3 5 6 (by decide)).1
theorem c2055 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 1 2 4 3 6 5 (by decide)).2
theorem c2056 : p 1 5 → p 1 2 → p 2 4 → p 3 4 → p 3 6 → p 5 6 → False :=
  (h 1 2 4 3 6 5 (by decide)).1
theorem c2057 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 1 2 4 5 3 6 (by decide)).2
theorem c2058 : p 1 6 → p 1 2 → p 2 4 → p 4 5 → p 3 5 → p 3 6 → False :=
  (h 1 2 4 5 3 6 (by decide)).1
theorem c2059 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 1 2 4 5 6 3 (by decide)).2
theorem c2060 : p 1 3 → p 1 2 → p 2 4 → p 4 5 → p 5 6 → p 3 6 → False :=
  (h 1 2 4 5 6 3 (by decide)).1
theorem c2061 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 1 2 4 6 3 5 (by decide)).2
theorem c2062 : p 1 5 → p 1 2 → p 2 4 → p 4 6 → p 3 6 → p 3 5 → False :=
  (h 1 2 4 6 3 5 (by decide)).1
theorem c2063 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 3 5 → False :=
  (h 1 2 4 6 5 3 (by decide)).2
theorem c2064 : p 1 3 → p 1 2 → p 2 4 → p 4 6 → p 5 6 → p 3 5 → False :=
  (h 1 2 4 6 5 3 (by decide)).1
theorem c2065 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 1 2 5 3 4 6 (by decide)).2
theorem c2066 : p 1 6 → p 1 2 → p 2 5 → p 3 5 → p 3 4 → p 4 6 → False :=
  (h 1 2 5 3 4 6 (by decide)).1
theorem c2067 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 1 2 5 3 6 4 (by decide)).2
theorem c2068 : p 1 4 → p 1 2 → p 2 5 → p 3 5 → p 3 6 → p 4 6 → False :=
  (h 1 2 5 3 6 4 (by decide)).1
theorem c2069 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 1 2 5 4 3 6 (by decide)).2
theorem c2070 : p 1 6 → p 1 2 → p 2 5 → p 4 5 → p 3 4 → p 3 6 → False :=
  (h 1 2 5 4 3 6 (by decide)).1
theorem c2071 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 1 2 5 4 6 3 (by decide)).2
theorem c2072 : p 1 3 → p 1 2 → p 2 5 → p 4 5 → p 4 6 → p 3 6 → False :=
  (h 1 2 5 4 6 3 (by decide)).1
theorem c2073 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 4 → False :=
  (h 1 2 5 6 3 4 (by decide)).2
theorem c2074 : p 1 4 → p 1 2 → p 2 5 → p 5 6 → p 3 6 → p 3 4 → False :=
  (h 1 2 5 6 3 4 (by decide)).1
theorem c2075 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 3 4 → False :=
  (h 1 2 5 6 4 3 (by decide)).2
theorem c2076 : p 1 3 → p 1 2 → p 2 5 → p 5 6 → p 4 6 → p 3 4 → False :=
  (h 1 2 5 6 4 3 (by decide)).1
theorem c2077 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 1 2 6 3 4 5 (by decide)).2
theorem c2078 : p 1 5 → p 1 2 → p 2 6 → p 3 6 → p 3 4 → p 4 5 → False :=
  (h 1 2 6 3 4 5 (by decide)).1
theorem c2079 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 1 2 6 3 5 4 (by decide)).2
theorem c2080 : p 1 4 → p 1 2 → p 2 6 → p 3 6 → p 3 5 → p 4 5 → False :=
  (h 1 2 6 3 5 4 (by decide)).1
theorem c2081 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 1 2 6 4 3 5 (by decide)).2
theorem c2082 : p 1 5 → p 1 2 → p 2 6 → p 4 6 → p 3 4 → p 3 5 → False :=
  (h 1 2 6 4 3 5 (by decide)).1
theorem c2083 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 1 2 6 4 5 3 (by decide)).2
theorem c2084 : p 1 3 → p 1 2 → p 2 6 → p 4 6 → p 4 5 → p 3 5 → False :=
  (h 1 2 6 4 5 3 (by decide)).1
theorem c2085 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 1 2 6 5 3 4 (by decide)).2
theorem c2086 : p 1 4 → p 1 2 → p 2 6 → p 5 6 → p 3 5 → p 3 4 → False :=
  (h 1 2 6 5 3 4 (by decide)).1
theorem c2087 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 1 2 6 5 4 3 (by decide)).2
theorem c2088 : p 1 3 → p 1 2 → p 2 6 → p 5 6 → p 4 5 → p 3 4 → False :=
  (h 1 2 6 5 4 3 (by decide)).1
theorem c2089 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 1 3 2 4 5 6 (by decide)).2
theorem c2090 : p 1 6 → p 1 3 → p 2 3 → p 2 4 → p 4 5 → p 5 6 → False :=
  (h 1 3 2 4 5 6 (by decide)).1
theorem c2091 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 1 3 2 4 6 5 (by decide)).2
theorem c2092 : p 1 5 → p 1 3 → p 2 3 → p 2 4 → p 4 6 → p 5 6 → False :=
  (h 1 3 2 4 6 5 (by decide)).1
theorem c2093 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 1 3 2 5 4 6 (by decide)).2
theorem c2094 : p 1 6 → p 1 3 → p 2 3 → p 2 5 → p 4 5 → p 4 6 → False :=
  (h 1 3 2 5 4 6 (by decide)).1
theorem c2095 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 1 3 2 5 6 4 (by decide)).2
theorem c2096 : p 1 4 → p 1 3 → p 2 3 → p 2 5 → p 5 6 → p 4 6 → False :=
  (h 1 3 2 5 6 4 (by decide)).1
theorem c2097 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 1 3 2 6 4 5 (by decide)).2
theorem c2098 : p 1 5 → p 1 3 → p 2 3 → p 2 6 → p 4 6 → p 4 5 → False :=
  (h 1 3 2 6 4 5 (by decide)).1
theorem c2099 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 1 3 2 6 5 4 (by decide)).2
theorem c2100 : p 1 4 → p 1 3 → p 2 3 → p 2 6 → p 5 6 → p 4 5 → False :=
  (h 1 3 2 6 5 4 (by decide)).1
theorem c2101 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 1 3 4 2 5 6 (by decide)).2
theorem c2102 : p 1 6 → p 1 3 → p 3 4 → p 2 4 → p 2 5 → p 5 6 → False :=
  (h 1 3 4 2 5 6 (by decide)).1
theorem c2103 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 1 3 4 2 6 5 (by decide)).2
theorem c2104 : p 1 5 → p 1 3 → p 3 4 → p 2 4 → p 2 6 → p 5 6 → False :=
  (h 1 3 4 2 6 5 (by decide)).1
theorem c2105 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 1 3 4 5 2 6 (by decide)).2
theorem c2106 : p 1 6 → p 1 3 → p 3 4 → p 4 5 → p 2 5 → p 2 6 → False :=
  (h 1 3 4 5 2 6 (by decide)).1
theorem c2107 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 1 3 4 6 2 5 (by decide)).2
theorem c2108 : p 1 5 → p 1 3 → p 3 4 → p 4 6 → p 2 6 → p 2 5 → False :=
  (h 1 3 4 6 2 5 (by decide)).1
theorem c2109 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 1 3 5 2 4 6 (by decide)).2
theorem c2110 : p 1 6 → p 1 3 → p 3 5 → p 2 5 → p 2 4 → p 4 6 → False :=
  (h 1 3 5 2 4 6 (by decide)).1
theorem c2111 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 1 3 5 2 6 4 (by decide)).2
theorem c2112 : p 1 4 → p 1 3 → p 3 5 → p 2 5 → p 2 6 → p 4 6 → False :=
  (h 1 3 5 2 6 4 (by decide)).1
theorem c2113 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 1 3 5 4 2 6 (by decide)).2
theorem c2114 : p 1 6 → p 1 3 → p 3 5 → p 4 5 → p 2 4 → p 2 6 → False :=
  (h 1 3 5 4 2 6 (by decide)).1
theorem c2115 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 4 → False :=
  (h 1 3 5 6 2 4 (by decide)).2
theorem c2116 : p 1 4 → p 1 3 → p 3 5 → p 5 6 → p 2 6 → p 2 4 → False :=
  (h 1 3 5 6 2 4 (by decide)).1
theorem c2117 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 1 3 6 2 4 5 (by decide)).2
theorem c2118 : p 1 5 → p 1 3 → p 3 6 → p 2 6 → p 2 4 → p 4 5 → False :=
  (h 1 3 6 2 4 5 (by decide)).1
theorem c2119 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 1 3 6 2 5 4 (by decide)).2
theorem c2120 : p 1 4 → p 1 3 → p 3 6 → p 2 6 → p 2 5 → p 4 5 → False :=
  (h 1 3 6 2 5 4 (by decide)).1
theorem c2121 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 1 3 6 4 2 5 (by decide)).2
theorem c2122 : p 1 5 → p 1 3 → p 3 6 → p 4 6 → p 2 4 → p 2 5 → False :=
  (h 1 3 6 4 2 5 (by decide)).1
theorem c2123 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 1 3 6 5 2 4 (by decide)).2
theorem c2124 : p 1 4 → p 1 3 → p 3 6 → p 5 6 → p 2 5 → p 2 4 → False :=
  (h 1 3 6 5 2 4 (by decide)).1
theorem c2125 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 1 4 2 3 5 6 (by decide)).2
theorem c2126 : p 1 6 → p 1 4 → p 2 4 → p 2 3 → p 3 5 → p 5 6 → False :=
  (h 1 4 2 3 5 6 (by decide)).1
theorem c2127 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 1 4 2 3 6 5 (by decide)).2
theorem c2128 : p 1 5 → p 1 4 → p 2 4 → p 2 3 → p 3 6 → p 5 6 → False :=
  (h 1 4 2 3 6 5 (by decide)).1
theorem c2129 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 1 4 2 5 3 6 (by decide)).2
theorem c2130 : p 1 6 → p 1 4 → p 2 4 → p 2 5 → p 3 5 → p 3 6 → False :=
  (h 1 4 2 5 3 6 (by decide)).1
theorem c2131 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 1 4 2 6 3 5 (by decide)).2
theorem c2132 : p 1 5 → p 1 4 → p 2 4 → p 2 6 → p 3 6 → p 3 5 → False :=
  (h 1 4 2 6 3 5 (by decide)).1
theorem c2133 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 1 4 3 2 5 6 (by decide)).2
theorem c2134 : p 1 6 → p 1 4 → p 3 4 → p 2 3 → p 2 5 → p 5 6 → False :=
  (h 1 4 3 2 5 6 (by decide)).1
theorem c2135 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 1 4 3 2 6 5 (by decide)).2
theorem c2136 : p 1 5 → p 1 4 → p 3 4 → p 2 3 → p 2 6 → p 5 6 → False :=
  (h 1 4 3 2 6 5 (by decide)).1
theorem c2137 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 1 4 3 5 2 6 (by decide)).2
theorem c2138 : p 1 6 → p 1 4 → p 3 4 → p 3 5 → p 2 5 → p 2 6 → False :=
  (h 1 4 3 5 2 6 (by decide)).1
theorem c2139 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 1 4 3 6 2 5 (by decide)).2
theorem c2140 : p 1 5 → p 1 4 → p 3 4 → p 3 6 → p 2 6 → p 2 5 → False :=
  (h 1 4 3 6 2 5 (by decide)).1
theorem c2141 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 1 4 5 2 3 6 (by decide)).2
theorem c2142 : p 1 6 → p 1 4 → p 4 5 → p 2 5 → p 2 3 → p 3 6 → False :=
  (h 1 4 5 2 3 6 (by decide)).1
theorem c2143 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 1 4 5 3 2 6 (by decide)).2
theorem c2144 : p 1 6 → p 1 4 → p 4 5 → p 3 5 → p 2 3 → p 2 6 → False :=
  (h 1 4 5 3 2 6 (by decide)).1
theorem c2145 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 1 4 6 2 3 5 (by decide)).2
theorem c2146 : p 1 5 → p 1 4 → p 4 6 → p 2 6 → p 2 3 → p 3 5 → False :=
  (h 1 4 6 2 3 5 (by decide)).1
theorem c2147 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 1 4 6 3 2 5 (by decide)).2
theorem c2148 : p 1 5 → p 1 4 → p 4 6 → p 3 6 → p 2 3 → p 2 5 → False :=
  (h 1 4 6 3 2 5 (by decide)).1
theorem c2149 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 1 5 2 3 4 6 (by decide)).2
theorem c2150 : p 1 6 → p 1 5 → p 2 5 → p 2 3 → p 3 4 → p 4 6 → False :=
  (h 1 5 2 3 4 6 (by decide)).1
theorem c2151 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 1 5 2 4 3 6 (by decide)).2
theorem c2152 : p 1 6 → p 1 5 → p 2 5 → p 2 4 → p 3 4 → p 3 6 → False :=
  (h 1 5 2 4 3 6 (by decide)).1
theorem c2153 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 1 5 3 2 4 6 (by decide)).2
theorem c2154 : p 1 6 → p 1 5 → p 3 5 → p 2 3 → p 2 4 → p 4 6 → False :=
  (h 1 5 3 2 4 6 (by decide)).1
theorem c2155 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 1 5 3 4 2 6 (by decide)).2
theorem c2156 : p 1 6 → p 1 5 → p 3 5 → p 3 4 → p 2 4 → p 2 6 → False :=
  (h 1 5 3 4 2 6 (by decide)).1
theorem c2157 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 1 5 4 2 3 6 (by decide)).2
theorem c2158 : p 1 6 → p 1 5 → p 4 5 → p 2 4 → p 2 3 → p 3 6 → False :=
  (h 1 5 4 2 3 6 (by decide)).1
theorem c2159 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 1 5 4 3 2 6 (by decide)).2
theorem c2160 : p 1 6 → p 1 5 → p 4 5 → p 3 4 → p 2 3 → p 2 6 → False :=
  (h 1 5 4 3 2 6 (by decide)).1
theorem c2161 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 1 2 3 4 5 7 (by decide)).2
theorem c2162 : p 1 7 → p 1 2 → p 2 3 → p 3 4 → p 4 5 → p 5 7 → False :=
  (h 1 2 3 4 5 7 (by decide)).1
theorem c2163 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 1 2 3 4 7 5 (by decide)).2
theorem c2164 : p 1 5 → p 1 2 → p 2 3 → p 3 4 → p 4 7 → p 5 7 → False :=
  (h 1 2 3 4 7 5 (by decide)).1
theorem c2165 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 1 2 3 5 4 7 (by decide)).2
theorem c2166 : p 1 7 → p 1 2 → p 2 3 → p 3 5 → p 4 5 → p 4 7 → False :=
  (h 1 2 3 5 4 7 (by decide)).1
theorem c2167 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 1 2 3 5 7 4 (by decide)).2
theorem c2168 : p 1 4 → p 1 2 → p 2 3 → p 3 5 → p 5 7 → p 4 7 → False :=
  (h 1 2 3 5 7 4 (by decide)).1
theorem c2169 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 1 2 3 7 4 5 (by decide)).2
theorem c2170 : p 1 5 → p 1 2 → p 2 3 → p 3 7 → p 4 7 → p 4 5 → False :=
  (h 1 2 3 7 4 5 (by decide)).1
theorem c2171 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 1 2 3 7 5 4 (by decide)).2
theorem c2172 : p 1 4 → p 1 2 → p 2 3 → p 3 7 → p 5 7 → p 4 5 → False :=
  (h 1 2 3 7 5 4 (by decide)).1
theorem c2173 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 1 2 4 3 5 7 (by decide)).2
theorem c2174 : p 1 7 → p 1 2 → p 2 4 → p 3 4 → p 3 5 → p 5 7 → False :=
  (h 1 2 4 3 5 7 (by decide)).1
theorem c2175 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 1 2 4 3 7 5 (by decide)).2
theorem c2176 : p 1 5 → p 1 2 → p 2 4 → p 3 4 → p 3 7 → p 5 7 → False :=
  (h 1 2 4 3 7 5 (by decide)).1
theorem c2177 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 1 2 4 5 3 7 (by decide)).2
theorem c2178 : p 1 7 → p 1 2 → p 2 4 → p 4 5 → p 3 5 → p 3 7 → False :=
  (h 1 2 4 5 3 7 (by decide)).1
theorem c2179 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 1 2 4 5 7 3 (by decide)).2
theorem c2180 : p 1 3 → p 1 2 → p 2 4 → p 4 5 → p 5 7 → p 3 7 → False :=
  (h 1 2 4 5 7 3 (by decide)).1
theorem c2181 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 1 2 4 7 3 5 (by decide)).2
theorem c2182 : p 1 5 → p 1 2 → p 2 4 → p 4 7 → p 3 7 → p 3 5 → False :=
  (h 1 2 4 7 3 5 (by decide)).1
theorem c2183 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 3 5 → False :=
  (h 1 2 4 7 5 3 (by decide)).2
theorem c2184 : p 1 3 → p 1 2 → p 2 4 → p 4 7 → p 5 7 → p 3 5 → False :=
  (h 1 2 4 7 5 3 (by decide)).1
theorem c2185 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 1 2 5 3 4 7 (by decide)).2
theorem c2186 : p 1 7 → p 1 2 → p 2 5 → p 3 5 → p 3 4 → p 4 7 → False :=
  (h 1 2 5 3 4 7 (by decide)).1
theorem c2187 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 1 2 5 3 7 4 (by decide)).2
theorem c2188 : p 1 4 → p 1 2 → p 2 5 → p 3 5 → p 3 7 → p 4 7 → False :=
  (h 1 2 5 3 7 4 (by decide)).1
theorem c2189 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 1 2 5 4 3 7 (by decide)).2
theorem c2190 : p 1 7 → p 1 2 → p 2 5 → p 4 5 → p 3 4 → p 3 7 → False :=
  (h 1 2 5 4 3 7 (by decide)).1
theorem c2191 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 1 2 5 4 7 3 (by decide)).2
theorem c2192 : p 1 3 → p 1 2 → p 2 5 → p 4 5 → p 4 7 → p 3 7 → False :=
  (h 1 2 5 4 7 3 (by decide)).1
theorem c2193 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 4 → False :=
  (h 1 2 5 7 3 4 (by decide)).2
theorem c2194 : p 1 4 → p 1 2 → p 2 5 → p 5 7 → p 3 7 → p 3 4 → False :=
  (h 1 2 5 7 3 4 (by decide)).1
theorem c2195 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 3 4 → False :=
  (h 1 2 5 7 4 3 (by decide)).2
theorem c2196 : p 1 3 → p 1 2 → p 2 5 → p 5 7 → p 4 7 → p 3 4 → False :=
  (h 1 2 5 7 4 3 (by decide)).1
theorem c2197 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 1 2 7 3 4 5 (by decide)).2
theorem c2198 : p 1 5 → p 1 2 → p 2 7 → p 3 7 → p 3 4 → p 4 5 → False :=
  (h 1 2 7 3 4 5 (by decide)).1
theorem c2199 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 1 2 7 3 5 4 (by decide)).2
theorem c2200 : p 1 4 → p 1 2 → p 2 7 → p 3 7 → p 3 5 → p 4 5 → False :=
  (h 1 2 7 3 5 4 (by decide)).1
theorem c2201 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 1 2 7 4 3 5 (by decide)).2
theorem c2202 : p 1 5 → p 1 2 → p 2 7 → p 4 7 → p 3 4 → p 3 5 → False :=
  (h 1 2 7 4 3 5 (by decide)).1
theorem c2203 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 1 2 7 4 5 3 (by decide)).2
theorem c2204 : p 1 3 → p 1 2 → p 2 7 → p 4 7 → p 4 5 → p 3 5 → False :=
  (h 1 2 7 4 5 3 (by decide)).1
theorem c2205 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 1 2 7 5 3 4 (by decide)).2
end A5.SixCert
