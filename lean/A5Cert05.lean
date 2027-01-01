import A5Cert04
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c1006 : p 0 6 → p 0 1 → p 1 7 → p 5 7 → p 2 5 → p 2 6 → False :=
  (h 0 1 7 5 2 6 (by decide)).1
theorem c1007 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 2 6 → False :=
  (h 0 1 7 5 6 2 (by decide)).2
theorem c1008 : p 0 2 → p 0 1 → p 1 7 → p 5 7 → p 5 6 → p 2 6 → False :=
  (h 0 1 7 5 6 2 (by decide)).1
theorem c1009 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 2 1 6 5 7 (by decide)).2
theorem c1010 : p 0 7 → p 0 2 → p 1 2 → p 1 6 → p 5 6 → p 5 7 → False :=
  (h 0 2 1 6 5 7 (by decide)).1
theorem c1011 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 2 1 7 5 6 (by decide)).2
theorem c1012 : p 0 6 → p 0 2 → p 1 2 → p 1 7 → p 5 7 → p 5 6 → False :=
  (h 0 2 1 7 5 6 (by decide)).1
theorem c1013 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 2 5 6 1 7 (by decide)).2
theorem c1014 : p 0 7 → p 0 2 → p 2 5 → p 5 6 → p 1 6 → p 1 7 → False :=
  (h 0 2 5 6 1 7 (by decide)).1
theorem c1015 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 2 5 7 1 6 (by decide)).2
theorem c1016 : p 0 6 → p 0 2 → p 2 5 → p 5 7 → p 1 7 → p 1 6 → False :=
  (h 0 2 5 7 1 6 (by decide)).1
theorem c1017 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 2 6 1 5 7 (by decide)).2
theorem c1018 : p 0 7 → p 0 2 → p 2 6 → p 1 6 → p 1 5 → p 5 7 → False :=
  (h 0 2 6 1 5 7 (by decide)).1
theorem c1019 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 2 6 1 7 5 (by decide)).2
theorem c1020 : p 0 5 → p 0 2 → p 2 6 → p 1 6 → p 1 7 → p 5 7 → False :=
  (h 0 2 6 1 7 5 (by decide)).1
theorem c1021 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 2 6 5 1 7 (by decide)).2
theorem c1022 : p 0 7 → p 0 2 → p 2 6 → p 5 6 → p 1 5 → p 1 7 → False :=
  (h 0 2 6 5 1 7 (by decide)).1
theorem c1023 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 2 7 1 5 6 (by decide)).2
theorem c1024 : p 0 6 → p 0 2 → p 2 7 → p 1 7 → p 1 5 → p 5 6 → False :=
  (h 0 2 7 1 5 6 (by decide)).1
theorem c1025 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 2 7 1 6 5 (by decide)).2
theorem c1026 : p 0 5 → p 0 2 → p 2 7 → p 1 7 → p 1 6 → p 5 6 → False :=
  (h 0 2 7 1 6 5 (by decide)).1
theorem c1027 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 2 7 5 1 6 (by decide)).2
theorem c1028 : p 0 6 → p 0 2 → p 2 7 → p 5 7 → p 1 5 → p 1 6 → False :=
  (h 0 2 7 5 1 6 (by decide)).1
theorem c1029 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 5 1 6 2 7 (by decide)).2
theorem c1030 : p 0 7 → p 0 5 → p 1 5 → p 1 6 → p 2 6 → p 2 7 → False :=
  (h 0 5 1 6 2 7 (by decide)).1
theorem c1031 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 5 1 7 2 6 (by decide)).2
theorem c1032 : p 0 6 → p 0 5 → p 1 5 → p 1 7 → p 2 7 → p 2 6 → False :=
  (h 0 5 1 7 2 6 (by decide)).1
theorem c1033 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 5 2 6 1 7 (by decide)).2
theorem c1034 : p 0 7 → p 0 5 → p 2 5 → p 2 6 → p 1 6 → p 1 7 → False :=
  (h 0 5 2 6 1 7 (by decide)).1
theorem c1035 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 5 2 7 1 6 (by decide)).2
theorem c1036 : p 0 6 → p 0 5 → p 2 5 → p 2 7 → p 1 7 → p 1 6 → False :=
  (h 0 5 2 7 1 6 (by decide)).1
theorem c1037 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 5 6 1 2 7 (by decide)).2
theorem c1038 : p 0 7 → p 0 5 → p 5 6 → p 1 6 → p 1 2 → p 2 7 → False :=
  (h 0 5 6 1 2 7 (by decide)).1
theorem c1039 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 5 6 2 1 7 (by decide)).2
theorem c1040 : p 0 7 → p 0 5 → p 5 6 → p 2 6 → p 1 2 → p 1 7 → False :=
  (h 0 5 6 2 1 7 (by decide)).1
theorem c1041 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 5 7 1 2 6 (by decide)).2
theorem c1042 : p 0 6 → p 0 5 → p 5 7 → p 1 7 → p 1 2 → p 2 6 → False :=
  (h 0 5 7 1 2 6 (by decide)).1
theorem c1043 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 5 7 2 1 6 (by decide)).2
theorem c1044 : p 0 6 → p 0 5 → p 5 7 → p 2 7 → p 1 2 → p 1 6 → False :=
  (h 0 5 7 2 1 6 (by decide)).1
theorem c1045 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 6 1 2 5 7 (by decide)).2
theorem c1046 : p 0 7 → p 0 6 → p 1 6 → p 1 2 → p 2 5 → p 5 7 → False :=
  (h 0 6 1 2 5 7 (by decide)).1
theorem c1047 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 6 1 5 2 7 (by decide)).2
theorem c1048 : p 0 7 → p 0 6 → p 1 6 → p 1 5 → p 2 5 → p 2 7 → False :=
  (h 0 6 1 5 2 7 (by decide)).1
theorem c1049 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 6 2 1 5 7 (by decide)).2
theorem c1050 : p 0 7 → p 0 6 → p 2 6 → p 1 2 → p 1 5 → p 5 7 → False :=
  (h 0 6 2 1 5 7 (by decide)).1
theorem c1051 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 6 2 5 1 7 (by decide)).2
theorem c1052 : p 0 7 → p 0 6 → p 2 6 → p 2 5 → p 1 5 → p 1 7 → False :=
  (h 0 6 2 5 1 7 (by decide)).1
theorem c1053 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 6 5 1 2 7 (by decide)).2
theorem c1054 : p 0 7 → p 0 6 → p 5 6 → p 1 5 → p 1 2 → p 2 7 → False :=
  (h 0 6 5 1 2 7 (by decide)).1
theorem c1055 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 6 5 2 1 7 (by decide)).2
theorem c1056 : p 0 7 → p 0 6 → p 5 6 → p 2 5 → p 1 2 → p 1 7 → False :=
  (h 0 6 5 2 1 7 (by decide)).1
theorem c1057 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 1 3 4 5 6 (by decide)).2
theorem c1058 : p 0 6 → p 0 1 → p 1 3 → p 3 4 → p 4 5 → p 5 6 → False :=
  (h 0 1 3 4 5 6 (by decide)).1
theorem c1059 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 1 3 4 6 5 (by decide)).2
theorem c1060 : p 0 5 → p 0 1 → p 1 3 → p 3 4 → p 4 6 → p 5 6 → False :=
  (h 0 1 3 4 6 5 (by decide)).1
theorem c1061 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 1 3 5 4 6 (by decide)).2
theorem c1062 : p 0 6 → p 0 1 → p 1 3 → p 3 5 → p 4 5 → p 4 6 → False :=
  (h 0 1 3 5 4 6 (by decide)).1
theorem c1063 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 1 3 5 6 4 (by decide)).2
theorem c1064 : p 0 4 → p 0 1 → p 1 3 → p 3 5 → p 5 6 → p 4 6 → False :=
  (h 0 1 3 5 6 4 (by decide)).1
theorem c1065 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 0 1 3 6 4 5 (by decide)).2
theorem c1066 : p 0 5 → p 0 1 → p 1 3 → p 3 6 → p 4 6 → p 4 5 → False :=
  (h 0 1 3 6 4 5 (by decide)).1
theorem c1067 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 0 1 3 6 5 4 (by decide)).2
theorem c1068 : p 0 4 → p 0 1 → p 1 3 → p 3 6 → p 5 6 → p 4 5 → False :=
  (h 0 1 3 6 5 4 (by decide)).1
theorem c1069 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 1 4 3 5 6 (by decide)).2
theorem c1070 : p 0 6 → p 0 1 → p 1 4 → p 3 4 → p 3 5 → p 5 6 → False :=
  (h 0 1 4 3 5 6 (by decide)).1
theorem c1071 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 1 4 3 6 5 (by decide)).2
theorem c1072 : p 0 5 → p 0 1 → p 1 4 → p 3 4 → p 3 6 → p 5 6 → False :=
  (h 0 1 4 3 6 5 (by decide)).1
theorem c1073 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 1 4 5 3 6 (by decide)).2
theorem c1074 : p 0 6 → p 0 1 → p 1 4 → p 4 5 → p 3 5 → p 3 6 → False :=
  (h 0 1 4 5 3 6 (by decide)).1
theorem c1075 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 0 1 4 5 6 3 (by decide)).2
theorem c1076 : p 0 3 → p 0 1 → p 1 4 → p 4 5 → p 5 6 → p 3 6 → False :=
  (h 0 1 4 5 6 3 (by decide)).1
theorem c1077 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 0 1 4 6 3 5 (by decide)).2
theorem c1078 : p 0 5 → p 0 1 → p 1 4 → p 4 6 → p 3 6 → p 3 5 → False :=
  (h 0 1 4 6 3 5 (by decide)).1
theorem c1079 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 3 5 → False :=
  (h 0 1 4 6 5 3 (by decide)).2
theorem c1080 : p 0 3 → p 0 1 → p 1 4 → p 4 6 → p 5 6 → p 3 5 → False :=
  (h 0 1 4 6 5 3 (by decide)).1
theorem c1081 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 1 5 3 4 6 (by decide)).2
theorem c1082 : p 0 6 → p 0 1 → p 1 5 → p 3 5 → p 3 4 → p 4 6 → False :=
  (h 0 1 5 3 4 6 (by decide)).1
theorem c1083 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 0 1 5 3 6 4 (by decide)).2
theorem c1084 : p 0 4 → p 0 1 → p 1 5 → p 3 5 → p 3 6 → p 4 6 → False :=
  (h 0 1 5 3 6 4 (by decide)).1
theorem c1085 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 1 5 4 3 6 (by decide)).2
theorem c1086 : p 0 6 → p 0 1 → p 1 5 → p 4 5 → p 3 4 → p 3 6 → False :=
  (h 0 1 5 4 3 6 (by decide)).1
theorem c1087 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 0 1 5 4 6 3 (by decide)).2
theorem c1088 : p 0 3 → p 0 1 → p 1 5 → p 4 5 → p 4 6 → p 3 6 → False :=
  (h 0 1 5 4 6 3 (by decide)).1
theorem c1089 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 4 → False :=
  (h 0 1 5 6 3 4 (by decide)).2
theorem c1090 : p 0 4 → p 0 1 → p 1 5 → p 5 6 → p 3 6 → p 3 4 → False :=
  (h 0 1 5 6 3 4 (by decide)).1
theorem c1091 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 3 4 → False :=
  (h 0 1 5 6 4 3 (by decide)).2
theorem c1092 : p 0 3 → p 0 1 → p 1 5 → p 5 6 → p 4 6 → p 3 4 → False :=
  (h 0 1 5 6 4 3 (by decide)).1
theorem c1093 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 0 1 6 3 4 5 (by decide)).2
theorem c1094 : p 0 5 → p 0 1 → p 1 6 → p 3 6 → p 3 4 → p 4 5 → False :=
  (h 0 1 6 3 4 5 (by decide)).1
theorem c1095 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 0 1 6 3 5 4 (by decide)).2
theorem c1096 : p 0 4 → p 0 1 → p 1 6 → p 3 6 → p 3 5 → p 4 5 → False :=
  (h 0 1 6 3 5 4 (by decide)).1
theorem c1097 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 0 1 6 4 3 5 (by decide)).2
theorem c1098 : p 0 5 → p 0 1 → p 1 6 → p 4 6 → p 3 4 → p 3 5 → False :=
  (h 0 1 6 4 3 5 (by decide)).1
theorem c1099 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 0 1 6 4 5 3 (by decide)).2
theorem c1100 : p 0 3 → p 0 1 → p 1 6 → p 4 6 → p 4 5 → p 3 5 → False :=
  (h 0 1 6 4 5 3 (by decide)).1
theorem c1101 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 0 1 6 5 3 4 (by decide)).2
theorem c1102 : p 0 4 → p 0 1 → p 1 6 → p 5 6 → p 3 5 → p 3 4 → False :=
  (h 0 1 6 5 3 4 (by decide)).1
theorem c1103 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 0 1 6 5 4 3 (by decide)).2
theorem c1104 : p 0 3 → p 0 1 → p 1 6 → p 5 6 → p 4 5 → p 3 4 → False :=
  (h 0 1 6 5 4 3 (by decide)).1
theorem c1105 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 3 1 4 5 6 (by decide)).2
theorem c1106 : p 0 6 → p 0 3 → p 1 3 → p 1 4 → p 4 5 → p 5 6 → False :=
  (h 0 3 1 4 5 6 (by decide)).1
theorem c1107 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 3 1 4 6 5 (by decide)).2
theorem c1108 : p 0 5 → p 0 3 → p 1 3 → p 1 4 → p 4 6 → p 5 6 → False :=
  (h 0 3 1 4 6 5 (by decide)).1
theorem c1109 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 3 1 5 4 6 (by decide)).2
theorem c1110 : p 0 6 → p 0 3 → p 1 3 → p 1 5 → p 4 5 → p 4 6 → False :=
  (h 0 3 1 5 4 6 (by decide)).1
theorem c1111 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 3 1 5 6 4 (by decide)).2
theorem c1112 : p 0 4 → p 0 3 → p 1 3 → p 1 5 → p 5 6 → p 4 6 → False :=
  (h 0 3 1 5 6 4 (by decide)).1
theorem c1113 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 0 3 1 6 4 5 (by decide)).2
theorem c1114 : p 0 5 → p 0 3 → p 1 3 → p 1 6 → p 4 6 → p 4 5 → False :=
  (h 0 3 1 6 4 5 (by decide)).1
theorem c1115 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 0 3 1 6 5 4 (by decide)).2
theorem c1116 : p 0 4 → p 0 3 → p 1 3 → p 1 6 → p 5 6 → p 4 5 → False :=
  (h 0 3 1 6 5 4 (by decide)).1
theorem c1117 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 3 4 1 5 6 (by decide)).2
theorem c1118 : p 0 6 → p 0 3 → p 3 4 → p 1 4 → p 1 5 → p 5 6 → False :=
  (h 0 3 4 1 5 6 (by decide)).1
theorem c1119 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 3 4 1 6 5 (by decide)).2
theorem c1120 : p 0 5 → p 0 3 → p 3 4 → p 1 4 → p 1 6 → p 5 6 → False :=
  (h 0 3 4 1 6 5 (by decide)).1
theorem c1121 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 3 4 5 1 6 (by decide)).2
theorem c1122 : p 0 6 → p 0 3 → p 3 4 → p 4 5 → p 1 5 → p 1 6 → False :=
  (h 0 3 4 5 1 6 (by decide)).1
theorem c1123 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 5 → False :=
  (h 0 3 4 6 1 5 (by decide)).2
theorem c1124 : p 0 5 → p 0 3 → p 3 4 → p 4 6 → p 1 6 → p 1 5 → False :=
  (h 0 3 4 6 1 5 (by decide)).1
theorem c1125 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 3 5 1 4 6 (by decide)).2
theorem c1126 : p 0 6 → p 0 3 → p 3 5 → p 1 5 → p 1 4 → p 4 6 → False :=
  (h 0 3 5 1 4 6 (by decide)).1
theorem c1127 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 6 → ¬ p 4 6 → False :=
  (h 0 3 5 1 6 4 (by decide)).2
theorem c1128 : p 0 4 → p 0 3 → p 3 5 → p 1 5 → p 1 6 → p 4 6 → False :=
  (h 0 3 5 1 6 4 (by decide)).1
theorem c1129 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 3 5 4 1 6 (by decide)).2
theorem c1130 : p 0 6 → p 0 3 → p 3 5 → p 4 5 → p 1 4 → p 1 6 → False :=
  (h 0 3 5 4 1 6 (by decide)).1
theorem c1131 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 4 → False :=
  (h 0 3 5 6 1 4 (by decide)).2
theorem c1132 : p 0 4 → p 0 3 → p 3 5 → p 5 6 → p 1 6 → p 1 4 → False :=
  (h 0 3 5 6 1 4 (by decide)).1
theorem c1133 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 5 → False :=
  (h 0 3 6 1 4 5 (by decide)).2
theorem c1134 : p 0 5 → p 0 3 → p 3 6 → p 1 6 → p 1 4 → p 4 5 → False :=
  (h 0 3 6 1 4 5 (by decide)).1
theorem c1135 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 4 5 → False :=
  (h 0 3 6 1 5 4 (by decide)).2
theorem c1136 : p 0 4 → p 0 3 → p 3 6 → p 1 6 → p 1 5 → p 4 5 → False :=
  (h 0 3 6 1 5 4 (by decide)).1
theorem c1137 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 5 → False :=
  (h 0 3 6 4 1 5 (by decide)).2
theorem c1138 : p 0 5 → p 0 3 → p 3 6 → p 4 6 → p 1 4 → p 1 5 → False :=
  (h 0 3 6 4 1 5 (by decide)).1
theorem c1139 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 4 → False :=
  (h 0 3 6 5 1 4 (by decide)).2
theorem c1140 : p 0 4 → p 0 3 → p 3 6 → p 5 6 → p 1 5 → p 1 4 → False :=
  (h 0 3 6 5 1 4 (by decide)).1
theorem c1141 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 4 1 3 5 6 (by decide)).2
theorem c1142 : p 0 6 → p 0 4 → p 1 4 → p 1 3 → p 3 5 → p 5 6 → False :=
  (h 0 4 1 3 5 6 (by decide)).1
theorem c1143 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 4 1 3 6 5 (by decide)).2
theorem c1144 : p 0 5 → p 0 4 → p 1 4 → p 1 3 → p 3 6 → p 5 6 → False :=
  (h 0 4 1 3 6 5 (by decide)).1
theorem c1145 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 4 1 5 3 6 (by decide)).2
theorem c1146 : p 0 6 → p 0 4 → p 1 4 → p 1 5 → p 3 5 → p 3 6 → False :=
  (h 0 4 1 5 3 6 (by decide)).1
theorem c1147 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 0 4 1 6 3 5 (by decide)).2
theorem c1148 : p 0 5 → p 0 4 → p 1 4 → p 1 6 → p 3 6 → p 3 5 → False :=
  (h 0 4 1 6 3 5 (by decide)).1
theorem c1149 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 4 3 1 5 6 (by decide)).2
theorem c1150 : p 0 6 → p 0 4 → p 3 4 → p 1 3 → p 1 5 → p 5 6 → False :=
  (h 0 4 3 1 5 6 (by decide)).1
theorem c1151 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 4 3 1 6 5 (by decide)).2
theorem c1152 : p 0 5 → p 0 4 → p 3 4 → p 1 3 → p 1 6 → p 5 6 → False :=
  (h 0 4 3 1 6 5 (by decide)).1
theorem c1153 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 4 3 5 1 6 (by decide)).2
theorem c1154 : p 0 6 → p 0 4 → p 3 4 → p 3 5 → p 1 5 → p 1 6 → False :=
  (h 0 4 3 5 1 6 (by decide)).1
theorem c1155 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 5 → False :=
  (h 0 4 3 6 1 5 (by decide)).2
theorem c1156 : p 0 5 → p 0 4 → p 3 4 → p 3 6 → p 1 6 → p 1 5 → False :=
  (h 0 4 3 6 1 5 (by decide)).1
theorem c1157 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 4 5 1 3 6 (by decide)).2
theorem c1158 : p 0 6 → p 0 4 → p 4 5 → p 1 5 → p 1 3 → p 3 6 → False :=
  (h 0 4 5 1 3 6 (by decide)).1
theorem c1159 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 4 5 3 1 6 (by decide)).2
theorem c1160 : p 0 6 → p 0 4 → p 4 5 → p 3 5 → p 1 3 → p 1 6 → False :=
  (h 0 4 5 3 1 6 (by decide)).1
theorem c1161 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 5 → False :=
  (h 0 4 6 1 3 5 (by decide)).2
theorem c1162 : p 0 5 → p 0 4 → p 4 6 → p 1 6 → p 1 3 → p 3 5 → False :=
  (h 0 4 6 1 3 5 (by decide)).1
theorem c1163 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 5 → False :=
  (h 0 4 6 3 1 5 (by decide)).2
theorem c1164 : p 0 5 → p 0 4 → p 4 6 → p 3 6 → p 1 3 → p 1 5 → False :=
  (h 0 4 6 3 1 5 (by decide)).1
theorem c1165 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 5 1 3 4 6 (by decide)).2
theorem c1166 : p 0 6 → p 0 5 → p 1 5 → p 1 3 → p 3 4 → p 4 6 → False :=
  (h 0 5 1 3 4 6 (by decide)).1
theorem c1167 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 5 1 4 3 6 (by decide)).2
theorem c1168 : p 0 6 → p 0 5 → p 1 5 → p 1 4 → p 3 4 → p 3 6 → False :=
  (h 0 5 1 4 3 6 (by decide)).1
theorem c1169 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 5 3 1 4 6 (by decide)).2
theorem c1170 : p 0 6 → p 0 5 → p 3 5 → p 1 3 → p 1 4 → p 4 6 → False :=
  (h 0 5 3 1 4 6 (by decide)).1
theorem c1171 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 5 3 4 1 6 (by decide)).2
theorem c1172 : p 0 6 → p 0 5 → p 3 5 → p 3 4 → p 1 4 → p 1 6 → False :=
  (h 0 5 3 4 1 6 (by decide)).1
theorem c1173 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 5 4 1 3 6 (by decide)).2
theorem c1174 : p 0 6 → p 0 5 → p 4 5 → p 1 4 → p 1 3 → p 3 6 → False :=
  (h 0 5 4 1 3 6 (by decide)).1
theorem c1175 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 5 4 3 1 6 (by decide)).2
theorem c1176 : p 0 6 → p 0 5 → p 4 5 → p 3 4 → p 1 3 → p 1 6 → False :=
  (h 0 5 4 3 1 6 (by decide)).1
theorem c1177 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 1 3 4 5 7 (by decide)).2
theorem c1178 : p 0 7 → p 0 1 → p 1 3 → p 3 4 → p 4 5 → p 5 7 → False :=
  (h 0 1 3 4 5 7 (by decide)).1
theorem c1179 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 1 3 4 7 5 (by decide)).2
theorem c1180 : p 0 5 → p 0 1 → p 1 3 → p 3 4 → p 4 7 → p 5 7 → False :=
  (h 0 1 3 4 7 5 (by decide)).1
theorem c1181 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 1 3 5 4 7 (by decide)).2
theorem c1182 : p 0 7 → p 0 1 → p 1 3 → p 3 5 → p 4 5 → p 4 7 → False :=
  (h 0 1 3 5 4 7 (by decide)).1
theorem c1183 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 1 3 5 7 4 (by decide)).2
theorem c1184 : p 0 4 → p 0 1 → p 1 3 → p 3 5 → p 5 7 → p 4 7 → False :=
  (h 0 1 3 5 7 4 (by decide)).1
theorem c1185 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 0 1 3 7 4 5 (by decide)).2
theorem c1186 : p 0 5 → p 0 1 → p 1 3 → p 3 7 → p 4 7 → p 4 5 → False :=
  (h 0 1 3 7 4 5 (by decide)).1
theorem c1187 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 0 1 3 7 5 4 (by decide)).2
theorem c1188 : p 0 4 → p 0 1 → p 1 3 → p 3 7 → p 5 7 → p 4 5 → False :=
  (h 0 1 3 7 5 4 (by decide)).1
theorem c1189 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 1 4 3 5 7 (by decide)).2
theorem c1190 : p 0 7 → p 0 1 → p 1 4 → p 3 4 → p 3 5 → p 5 7 → False :=
  (h 0 1 4 3 5 7 (by decide)).1
theorem c1191 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 1 4 3 7 5 (by decide)).2
theorem c1192 : p 0 5 → p 0 1 → p 1 4 → p 3 4 → p 3 7 → p 5 7 → False :=
  (h 0 1 4 3 7 5 (by decide)).1
theorem c1193 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 1 4 5 3 7 (by decide)).2
theorem c1194 : p 0 7 → p 0 1 → p 1 4 → p 4 5 → p 3 5 → p 3 7 → False :=
  (h 0 1 4 5 3 7 (by decide)).1
theorem c1195 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 0 1 4 5 7 3 (by decide)).2
theorem c1196 : p 0 3 → p 0 1 → p 1 4 → p 4 5 → p 5 7 → p 3 7 → False :=
  (h 0 1 4 5 7 3 (by decide)).1
theorem c1197 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 0 1 4 7 3 5 (by decide)).2
theorem c1198 : p 0 5 → p 0 1 → p 1 4 → p 4 7 → p 3 7 → p 3 5 → False :=
  (h 0 1 4 7 3 5 (by decide)).1
theorem c1199 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 3 5 → False :=
  (h 0 1 4 7 5 3 (by decide)).2
theorem c1200 : p 0 3 → p 0 1 → p 1 4 → p 4 7 → p 5 7 → p 3 5 → False :=
  (h 0 1 4 7 5 3 (by decide)).1
theorem c1201 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 1 5 3 4 7 (by decide)).2
theorem c1202 : p 0 7 → p 0 1 → p 1 5 → p 3 5 → p 3 4 → p 4 7 → False :=
  (h 0 1 5 3 4 7 (by decide)).1
theorem c1203 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 0 1 5 3 7 4 (by decide)).2
theorem c1204 : p 0 4 → p 0 1 → p 1 5 → p 3 5 → p 3 7 → p 4 7 → False :=
  (h 0 1 5 3 7 4 (by decide)).1
theorem c1205 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 1 5 4 3 7 (by decide)).2
end A5.SixCert
