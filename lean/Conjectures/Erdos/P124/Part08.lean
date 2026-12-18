import Conjectures.Erdos.P124.Part07
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
lemma ept_check_925 : epkSearch [70,8,4,3] 71 259 = true :=
  by decide +kernel

lemma ept_check_926 : epkSearch [8,4,3] 70 260 = true :=
  ept_fork (A:=[8,4,3]) (n:=70) (i:=259) ept_check_924 ept_check_925

lemma ept_check_927 : epkSearch [69,8,4,3] 70 260 = true :=
  by decide +kernel

lemma ept_check_928 : epkSearch [8,4,3] 69 261 = true :=
  ept_fork (A:=[8,4,3]) (n:=69) (i:=260) ept_check_926 ept_check_927

lemma ept_check_929 : epkSearch [68,8,4,3] 69 261 = true :=
  by decide +kernel

lemma ept_check_930 : epkSearch [8,4,3] 68 262 = true :=
  ept_fork (A:=[8,4,3]) (n:=68) (i:=261) ept_check_928 ept_check_929

lemma ept_check_931 : epkSearch [67,8,4,3] 68 262 = true :=
  by decide +kernel

lemma ept_check_932 : epkSearch [8,4,3] 67 263 = true :=
  ept_fork (A:=[8,4,3]) (n:=67) (i:=262) ept_check_930 ept_check_931

lemma ept_check_933 : epkSearch [66,8,4,3] 67 263 = true :=
  by decide +kernel

lemma ept_check_934 : epkSearch [8,4,3] 66 264 = true :=
  ept_fork (A:=[8,4,3]) (n:=66) (i:=263) ept_check_932 ept_check_933

lemma ept_check_935 : epkSearch [65,8,4,3] 66 264 = true :=
  by decide +kernel

lemma ept_check_936 : epkSearch [8,4,3] 65 265 = true :=
  ept_fork (A:=[8,4,3]) (n:=65) (i:=264) ept_check_934 ept_check_935

lemma ept_check_937 : epkSearch [64,8,4,3] 133 197 = true :=
  by decide +kernel

lemma ept_check_938 : epkSearch [132,64,8,4,3] 133 197 = true :=
  by decide +kernel

lemma ept_check_939 : epkSearch [64,8,4,3] 132 198 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=132) (i:=197) ept_check_937 ept_check_938

lemma ept_check_940 : epkSearch [131,64,8,4,3] 132 198 = true :=
  by decide +kernel

lemma ept_check_941 : epkSearch [64,8,4,3] 131 199 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=131) (i:=198) ept_check_939 ept_check_940

lemma ept_check_942 : epkSearch [130,64,8,4,3] 131 199 = true :=
  by decide +kernel

lemma ept_check_943 : epkSearch [64,8,4,3] 130 200 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=130) (i:=199) ept_check_941 ept_check_942

lemma ept_check_944 : epkSearch [129,64,8,4,3] 130 200 = true :=
  by decide +kernel

lemma ept_check_945 : epkSearch [64,8,4,3] 129 201 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=129) (i:=200) ept_check_943 ept_check_944

lemma ept_check_946 : epkSearch [128,64,8,4,3] 129 201 = true :=
  by decide +kernel

lemma ept_check_947 : epkSearch [64,8,4,3] 128 202 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=128) (i:=201) ept_check_945 ept_check_946

lemma ept_check_948 : epkSearch [127,64,8,4,3] 128 202 = true :=
  by decide +kernel

lemma ept_check_949 : epkSearch [64,8,4,3] 127 203 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=127) (i:=202) ept_check_947 ept_check_948

lemma ept_check_950 : epkSearch [126,64,8,4,3] 127 203 = true :=
  by decide +kernel

lemma ept_check_951 : epkSearch [64,8,4,3] 126 204 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=126) (i:=203) ept_check_949 ept_check_950

lemma ept_check_952 : epkSearch [125,64,8,4,3] 126 204 = true :=
  by decide +kernel

lemma ept_check_953 : epkSearch [64,8,4,3] 125 205 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=125) (i:=204) ept_check_951 ept_check_952

lemma ept_check_954 : epkSearch [124,64,8,4,3] 125 205 = true :=
  by decide +kernel

lemma ept_check_955 : epkSearch [64,8,4,3] 124 206 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=124) (i:=205) ept_check_953 ept_check_954

lemma ept_check_956 : epkSearch [123,64,8,4,3] 124 206 = true :=
  by decide +kernel

lemma ept_check_957 : epkSearch [64,8,4,3] 123 207 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=123) (i:=206) ept_check_955 ept_check_956

lemma ept_check_958 : epkSearch [122,64,8,4,3] 123 207 = true :=
  by decide +kernel

lemma ept_check_959 : epkSearch [64,8,4,3] 122 208 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=122) (i:=207) ept_check_957 ept_check_958

lemma ept_check_960 : epkSearch [121,64,8,4,3] 122 208 = true :=
  by decide +kernel

lemma ept_check_961 : epkSearch [64,8,4,3] 121 209 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=121) (i:=208) ept_check_959 ept_check_960

lemma ept_check_962 : epkSearch [120,64,8,4,3] 121 209 = true :=
  by decide +kernel

lemma ept_check_963 : epkSearch [64,8,4,3] 120 210 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=120) (i:=209) ept_check_961 ept_check_962

lemma ept_check_964 : epkSearch [119,64,8,4,3] 120 210 = true :=
  by decide +kernel

lemma ept_check_965 : epkSearch [64,8,4,3] 119 211 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=119) (i:=210) ept_check_963 ept_check_964

lemma ept_check_966 : epkSearch [118,64,8,4,3] 119 211 = true :=
  by decide +kernel

lemma ept_check_967 : epkSearch [64,8,4,3] 118 212 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=118) (i:=211) ept_check_965 ept_check_966

lemma ept_check_968 : epkSearch [117,64,8,4,3] 118 212 = true :=
  by decide +kernel

lemma ept_check_969 : epkSearch [64,8,4,3] 117 213 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=117) (i:=212) ept_check_967 ept_check_968

lemma ept_check_970 : epkSearch [116,64,8,4,3] 117 213 = true :=
  by decide +kernel

lemma ept_check_971 : epkSearch [64,8,4,3] 116 214 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=116) (i:=213) ept_check_969 ept_check_970

lemma ept_check_972 : epkSearch [115,64,8,4,3] 116 214 = true :=
  by decide +kernel

lemma ept_check_973 : epkSearch [64,8,4,3] 115 215 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=115) (i:=214) ept_check_971 ept_check_972

lemma ept_check_974 : epkSearch [114,64,8,4,3] 115 215 = true :=
  by decide +kernel

lemma ept_check_975 : epkSearch [64,8,4,3] 114 216 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=114) (i:=215) ept_check_973 ept_check_974

lemma ept_check_976 : epkSearch [113,64,8,4,3] 114 216 = true :=
  by decide +kernel

lemma ept_check_977 : epkSearch [64,8,4,3] 113 217 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=113) (i:=216) ept_check_975 ept_check_976

lemma ept_check_978 : epkSearch [112,64,8,4,3] 113 217 = true :=
  by decide +kernel

lemma ept_check_979 : epkSearch [64,8,4,3] 112 218 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=112) (i:=217) ept_check_977 ept_check_978

lemma ept_check_980 : epkSearch [111,64,8,4,3] 112 218 = true :=
  by decide +kernel

lemma ept_check_981 : epkSearch [64,8,4,3] 111 219 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=111) (i:=218) ept_check_979 ept_check_980

lemma ept_check_982 : epkSearch [110,64,8,4,3] 111 219 = true :=
  by decide +kernel

lemma ept_check_983 : epkSearch [64,8,4,3] 110 220 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=110) (i:=219) ept_check_981 ept_check_982

lemma ept_check_984 : epkSearch [109,64,8,4,3] 110 220 = true :=
  by decide +kernel

lemma ept_check_985 : epkSearch [64,8,4,3] 109 221 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=109) (i:=220) ept_check_983 ept_check_984

lemma ept_check_986 : epkSearch [108,64,8,4,3] 109 221 = true :=
  by decide +kernel

lemma ept_check_987 : epkSearch [64,8,4,3] 108 222 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=108) (i:=221) ept_check_985 ept_check_986

lemma ept_check_988 : epkSearch [107,64,8,4,3] 108 222 = true :=
  by decide +kernel

lemma ept_check_989 : epkSearch [64,8,4,3] 107 223 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=107) (i:=222) ept_check_987 ept_check_988

lemma ept_check_990 : epkSearch [106,64,8,4,3] 107 223 = true :=
  by decide +kernel

lemma ept_check_991 : epkSearch [64,8,4,3] 106 224 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=106) (i:=223) ept_check_989 ept_check_990

lemma ept_check_992 : epkSearch [105,64,8,4,3] 106 224 = true :=
  by decide +kernel

lemma ept_check_993 : epkSearch [64,8,4,3] 105 225 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=105) (i:=224) ept_check_991 ept_check_992

lemma ept_check_994 : epkSearch [104,64,8,4,3] 105 225 = true :=
  by decide +kernel

lemma ept_check_995 : epkSearch [64,8,4,3] 104 226 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=104) (i:=225) ept_check_993 ept_check_994

lemma ept_check_996 : epkSearch [103,64,8,4,3] 104 226 = true :=
  by decide +kernel

lemma ept_check_997 : epkSearch [64,8,4,3] 103 227 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=103) (i:=226) ept_check_995 ept_check_996

lemma ept_check_998 : epkSearch [102,64,8,4,3] 103 227 = true :=
  by decide +kernel

lemma ept_check_999 : epkSearch [64,8,4,3] 102 228 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=102) (i:=227) ept_check_997 ept_check_998

lemma ept_check_1000 : epkSearch [101,64,8,4,3] 102 228 = true :=
  by decide +kernel

lemma ept_check_1001 : epkSearch [64,8,4,3] 101 229 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=101) (i:=228) ept_check_999 ept_check_1000

lemma ept_check_1002 : epkSearch [100,64,8,4,3] 101 229 = true :=
  by decide +kernel

lemma ept_check_1003 : epkSearch [64,8,4,3] 100 230 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=100) (i:=229) ept_check_1001 ept_check_1002

lemma ept_check_1004 : epkSearch [99,64,8,4,3] 100 230 = true :=
  by decide +kernel

lemma ept_check_1005 : epkSearch [64,8,4,3] 99 231 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=99) (i:=230) ept_check_1003 ept_check_1004

lemma ept_check_1006 : epkSearch [98,64,8,4,3] 99 231 = true :=
  by decide +kernel

lemma ept_check_1007 : epkSearch [64,8,4,3] 98 232 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=98) (i:=231) ept_check_1005 ept_check_1006

lemma ept_check_1008 : epkSearch [97,64,8,4,3] 98 232 = true :=
  by decide +kernel

lemma ept_check_1009 : epkSearch [64,8,4,3] 97 233 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=97) (i:=232) ept_check_1007 ept_check_1008

lemma ept_check_1010 : epkSearch [96,64,8,4,3] 97 233 = true :=
  by decide +kernel

lemma ept_check_1011 : epkSearch [64,8,4,3] 96 234 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=96) (i:=233) ept_check_1009 ept_check_1010

lemma ept_check_1012 : epkSearch [95,64,8,4,3] 96 234 = true :=
  by decide +kernel

lemma ept_check_1013 : epkSearch [64,8,4,3] 95 235 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=95) (i:=234) ept_check_1011 ept_check_1012

lemma ept_check_1014 : epkSearch [94,64,8,4,3] 95 235 = true :=
  by decide +kernel

lemma ept_check_1015 : epkSearch [64,8,4,3] 94 236 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=94) (i:=235) ept_check_1013 ept_check_1014

lemma ept_check_1016 : epkSearch [93,64,8,4,3] 94 236 = true :=
  by decide +kernel

lemma ept_check_1017 : epkSearch [64,8,4,3] 93 237 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=93) (i:=236) ept_check_1015 ept_check_1016

lemma ept_check_1018 : epkSearch [92,64,8,4,3] 93 237 = true :=
  by decide +kernel

lemma ept_check_1019 : epkSearch [64,8,4,3] 92 238 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=92) (i:=237) ept_check_1017 ept_check_1018

lemma ept_check_1020 : epkSearch [91,64,8,4,3] 92 238 = true :=
  by decide +kernel

lemma ept_check_1021 : epkSearch [64,8,4,3] 91 239 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=91) (i:=238) ept_check_1019 ept_check_1020

lemma ept_check_1022 : epkSearch [90,64,8,4,3] 91 239 = true :=
  by decide +kernel

lemma ept_check_1023 : epkSearch [64,8,4,3] 90 240 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=90) (i:=239) ept_check_1021 ept_check_1022

lemma ept_check_1024 : epkSearch [89,64,8,4,3] 90 240 = true :=
  by decide +kernel

lemma ept_check_1025 : epkSearch [64,8,4,3] 89 241 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=89) (i:=240) ept_check_1023 ept_check_1024

lemma ept_check_1026 : epkSearch [88,64,8,4,3] 89 241 = true :=
  by decide +kernel

lemma ept_check_1027 : epkSearch [64,8,4,3] 88 242 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=88) (i:=241) ept_check_1025 ept_check_1026

lemma ept_check_1028 : epkSearch [87,64,8,4,3] 88 242 = true :=
  by decide +kernel

lemma ept_check_1029 : epkSearch [64,8,4,3] 87 243 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=87) (i:=242) ept_check_1027 ept_check_1028

lemma ept_check_1030 : epkSearch [86,64,8,4,3] 87 243 = true :=
  by decide +kernel

lemma ept_check_1031 : epkSearch [64,8,4,3] 86 244 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=86) (i:=243) ept_check_1029 ept_check_1030

lemma ept_check_1032 : epkSearch [85,64,8,4,3] 86 244 = true :=
  by decide +kernel

lemma ept_check_1033 : epkSearch [64,8,4,3] 85 245 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=85) (i:=244) ept_check_1031 ept_check_1032

lemma ept_check_1034 : epkSearch [84,64,8,4,3] 85 245 = true :=
  by decide +kernel

lemma ept_check_1035 : epkSearch [64,8,4,3] 84 246 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=84) (i:=245) ept_check_1033 ept_check_1034

lemma ept_check_1036 : epkSearch [83,64,8,4,3] 84 246 = true :=
  by decide +kernel

lemma ept_check_1037 : epkSearch [64,8,4,3] 83 247 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=83) (i:=246) ept_check_1035 ept_check_1036

lemma ept_check_1038 : epkSearch [82,64,8,4,3] 83 247 = true :=
  by decide +kernel

lemma ept_check_1039 : epkSearch [64,8,4,3] 82 248 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=82) (i:=247) ept_check_1037 ept_check_1038

lemma ept_check_1040 : epkSearch [81,64,8,4,3] 82 248 = true :=
  by decide +kernel

lemma ept_check_1041 : epkSearch [64,8,4,3] 81 249 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=81) (i:=248) ept_check_1039 ept_check_1040

lemma ept_check_1042 : epkSearch [80,64,8,4,3] 81 249 = true :=
  by decide +kernel

lemma ept_check_1043 : epkSearch [64,8,4,3] 80 250 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=80) (i:=249) ept_check_1041 ept_check_1042

lemma ept_check_1044 : epkSearch [79,64,8,4,3] 80 250 = true :=
  by decide +kernel

lemma ept_check_1045 : epkSearch [64,8,4,3] 79 251 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=79) (i:=250) ept_check_1043 ept_check_1044

lemma ept_check_1046 : epkSearch [78,64,8,4,3] 79 251 = true :=
  by decide +kernel

lemma ept_check_1047 : epkSearch [64,8,4,3] 78 252 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=78) (i:=251) ept_check_1045 ept_check_1046

lemma ept_check_1048 : epkSearch [77,64,8,4,3] 78 252 = true :=
  by decide +kernel

lemma ept_check_1049 : epkSearch [64,8,4,3] 77 253 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=77) (i:=252) ept_check_1047 ept_check_1048

lemma ept_check_1050 : epkSearch [76,64,8,4,3] 77 253 = true :=
  by decide +kernel

lemma ept_check_1051 : epkSearch [64,8,4,3] 76 254 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=76) (i:=253) ept_check_1049 ept_check_1050

lemma ept_check_1052 : epkSearch [75,64,8,4,3] 76 254 = true :=
  by decide +kernel

lemma ept_check_1053 : epkSearch [64,8,4,3] 75 255 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=75) (i:=254) ept_check_1051 ept_check_1052

lemma ept_check_1054 : epkSearch [74,64,8,4,3] 75 255 = true :=
  by decide +kernel

lemma ept_check_1055 : epkSearch [64,8,4,3] 74 256 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=74) (i:=255) ept_check_1053 ept_check_1054

lemma ept_check_1056 : epkSearch [73,64,8,4,3] 74 256 = true :=
  by decide +kernel

lemma ept_check_1057 : epkSearch [64,8,4,3] 73 257 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=73) (i:=256) ept_check_1055 ept_check_1056

lemma ept_check_1058 : epkSearch [72,64,8,4,3] 73 257 = true :=
  by decide +kernel

lemma ept_check_1059 : epkSearch [64,8,4,3] 72 258 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=72) (i:=257) ept_check_1057 ept_check_1058

lemma ept_check_1060 : epkSearch [71,64,8,4,3] 72 258 = true :=
  by decide +kernel

lemma ept_check_1061 : epkSearch [64,8,4,3] 71 259 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=71) (i:=258) ept_check_1059 ept_check_1060

lemma ept_check_1062 : epkSearch [70,64,8,4,3] 71 259 = true :=
  by decide +kernel

lemma ept_check_1063 : epkSearch [64,8,4,3] 70 260 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=70) (i:=259) ept_check_1061 ept_check_1062

lemma ept_check_1064 : epkSearch [69,64,8,4,3] 70 260 = true :=
  by decide +kernel

lemma ept_check_1065 : epkSearch [64,8,4,3] 69 261 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=69) (i:=260) ept_check_1063 ept_check_1064

lemma ept_check_1066 : epkSearch [68,64,8,4,3] 69 261 = true :=
  by decide +kernel

lemma ept_check_1067 : epkSearch [64,8,4,3] 68 262 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=68) (i:=261) ept_check_1065 ept_check_1066

lemma ept_check_1068 : epkSearch [67,64,8,4,3] 68 262 = true :=
  by decide +kernel

lemma ept_check_1069 : epkSearch [64,8,4,3] 67 263 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=67) (i:=262) ept_check_1067 ept_check_1068

lemma ept_check_1070 : epkSearch [66,64,8,4,3] 67 263 = true :=
  by decide +kernel

lemma ept_check_1071 : epkSearch [64,8,4,3] 66 264 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=66) (i:=263) ept_check_1069 ept_check_1070

lemma ept_check_1072 : epkSearch [65,64,8,4,3] 66 264 = true :=
  by decide +kernel

lemma ept_check_1073 : epkSearch [64,8,4,3] 65 265 = true :=
  ept_fork (A:=[64,8,4,3]) (n:=65) (i:=264) ept_check_1071 ept_check_1072

lemma ept_check_1074 : epkSearch [8,4,3] 64 266 = true :=
  ept_fork (A:=[8,4,3]) (n:=64) (i:=265) ept_check_936 ept_check_1073

lemma ept_check_1075 : epkSearch [63,8,4,3] 64 266 = true :=
  by decide +kernel

lemma ept_check_1076 : epkSearch [8,4,3] 63 267 = true :=
  ept_fork (A:=[8,4,3]) (n:=63) (i:=266) ept_check_1074 ept_check_1075

lemma ept_check_1077 : epkSearch [62,8,4,3] 63 267 = true :=
  by decide +kernel

lemma ept_check_1078 : epkSearch [8,4,3] 62 268 = true :=
  ept_fork (A:=[8,4,3]) (n:=62) (i:=267) ept_check_1076 ept_check_1077

lemma ept_check_1079 : epkSearch [61,8,4,3] 62 268 = true :=
  by decide +kernel

lemma ept_check_1080 : epkSearch [8,4,3] 61 269 = true :=
  ept_fork (A:=[8,4,3]) (n:=61) (i:=268) ept_check_1078 ept_check_1079

lemma ept_check_1081 : epkSearch [60,8,4,3] 61 269 = true :=
  by decide +kernel

lemma ept_check_1082 : epkSearch [8,4,3] 60 270 = true :=
  ept_fork (A:=[8,4,3]) (n:=60) (i:=269) ept_check_1080 ept_check_1081

lemma ept_check_1083 : epkSearch [59,8,4,3] 60 270 = true :=
  by decide +kernel

lemma ept_check_1084 : epkSearch [8,4,3] 59 271 = true :=
  ept_fork (A:=[8,4,3]) (n:=59) (i:=270) ept_check_1082 ept_check_1083

lemma ept_check_1085 : epkSearch [58,8,4,3] 59 271 = true :=
  by decide +kernel

lemma ept_check_1086 : epkSearch [8,4,3] 58 272 = true :=
  ept_fork (A:=[8,4,3]) (n:=58) (i:=271) ept_check_1084 ept_check_1085

lemma ept_check_1087 : epkSearch [57,8,4,3] 58 272 = true :=
  by decide +kernel

lemma ept_check_1088 : epkSearch [8,4,3] 57 273 = true :=
  ept_fork (A:=[8,4,3]) (n:=57) (i:=272) ept_check_1086 ept_check_1087

lemma ept_check_1089 : epkSearch [56,8,4,3] 57 273 = true :=
  by decide +kernel

lemma ept_check_1090 : epkSearch [8,4,3] 56 274 = true :=
  ept_fork (A:=[8,4,3]) (n:=56) (i:=273) ept_check_1088 ept_check_1089

lemma ept_check_1091 : epkSearch [55,8,4,3] 56 274 = true :=
  by decide +kernel

lemma ept_check_1092 : epkSearch [8,4,3] 55 275 = true :=
  ept_fork (A:=[8,4,3]) (n:=55) (i:=274) ept_check_1090 ept_check_1091

lemma ept_check_1093 : epkSearch [54,8,4,3] 55 275 = true :=
  by decide +kernel

lemma ept_check_1094 : epkSearch [8,4,3] 54 276 = true :=
  ept_fork (A:=[8,4,3]) (n:=54) (i:=275) ept_check_1092 ept_check_1093

lemma ept_check_1095 : epkSearch [53,8,4,3] 54 276 = true :=
  by decide +kernel

lemma ept_check_1096 : epkSearch [8,4,3] 53 277 = true :=
  ept_fork (A:=[8,4,3]) (n:=53) (i:=276) ept_check_1094 ept_check_1095

lemma ept_check_1097 : epkSearch [52,8,4,3] 53 277 = true :=
  by decide +kernel

lemma ept_check_1098 : epkSearch [8,4,3] 52 278 = true :=
  ept_fork (A:=[8,4,3]) (n:=52) (i:=277) ept_check_1096 ept_check_1097

lemma ept_check_1099 : epkSearch [51,8,4,3] 52 278 = true :=
  by decide +kernel

lemma ept_check_1100 : epkSearch [8,4,3] 51 279 = true :=
  ept_fork (A:=[8,4,3]) (n:=51) (i:=278) ept_check_1098 ept_check_1099

lemma ept_check_1101 : epkSearch [50,8,4,3] 51 279 = true :=
  by decide +kernel

lemma ept_check_1102 : epkSearch [8,4,3] 50 280 = true :=
  ept_fork (A:=[8,4,3]) (n:=50) (i:=279) ept_check_1100 ept_check_1101

lemma ept_check_1103 : epkSearch [49,8,4,3] 50 280 = true :=
  by decide +kernel

lemma ept_check_1104 : epkSearch [8,4,3] 49 281 = true :=
  ept_fork (A:=[8,4,3]) (n:=49) (i:=280) ept_check_1102 ept_check_1103

lemma ept_check_1105 : epkSearch [48,8,4,3] 49 281 = true :=
  by decide +kernel

lemma ept_check_1106 : epkSearch [8,4,3] 48 282 = true :=
  ept_fork (A:=[8,4,3]) (n:=48) (i:=281) ept_check_1104 ept_check_1105

lemma ept_check_1107 : epkSearch [47,8,4,3] 48 282 = true :=
  by decide +kernel

lemma ept_check_1108 : epkSearch [8,4,3] 47 283 = true :=
  ept_fork (A:=[8,4,3]) (n:=47) (i:=282) ept_check_1106 ept_check_1107

lemma ept_check_1109 : epkSearch [46,8,4,3] 47 283 = true :=
  by decide +kernel

lemma ept_check_1110 : epkSearch [8,4,3] 46 284 = true :=
  ept_fork (A:=[8,4,3]) (n:=46) (i:=283) ept_check_1108 ept_check_1109

lemma ept_check_1111 : epkSearch [45,8,4,3] 46 284 = true :=
  by decide +kernel

lemma ept_check_1112 : epkSearch [8,4,3] 45 285 = true :=
  ept_fork (A:=[8,4,3]) (n:=45) (i:=284) ept_check_1110 ept_check_1111

lemma ept_check_1113 : epkSearch [44,8,4,3] 45 285 = true :=
  by decide +kernel

lemma ept_check_1114 : epkSearch [8,4,3] 44 286 = true :=
  ept_fork (A:=[8,4,3]) (n:=44) (i:=285) ept_check_1112 ept_check_1113

lemma ept_check_1115 : epkSearch [43,8,4,3] 44 286 = true :=
  by decide +kernel

lemma ept_check_1116 : epkSearch [8,4,3] 43 287 = true :=
  ept_fork (A:=[8,4,3]) (n:=43) (i:=286) ept_check_1114 ept_check_1115

lemma ept_check_1117 : epkSearch [42,8,4,3] 43 287 = true :=
  by decide +kernel

lemma ept_check_1118 : epkSearch [8,4,3] 42 288 = true :=
  ept_fork (A:=[8,4,3]) (n:=42) (i:=287) ept_check_1116 ept_check_1117

lemma ept_check_1119 : epkSearch [41,8,4,3] 42 288 = true :=
  by decide +kernel

lemma ept_check_1120 : epkSearch [8,4,3] 41 289 = true :=
  ept_fork (A:=[8,4,3]) (n:=41) (i:=288) ept_check_1118 ept_check_1119

lemma ept_check_1121 : epkSearch [40,8,4,3] 41 289 = true :=
  by decide +kernel

lemma ept_check_1122 : epkSearch [8,4,3] 40 290 = true :=
  ept_fork (A:=[8,4,3]) (n:=40) (i:=289) ept_check_1120 ept_check_1121

lemma ept_check_1123 : epkSearch [39,8,4,3] 40 290 = true :=
  by decide +kernel

lemma ept_check_1124 : epkSearch [8,4,3] 39 291 = true :=
  ept_fork (A:=[8,4,3]) (n:=39) (i:=290) ept_check_1122 ept_check_1123

lemma ept_check_1125 : epkSearch [38,8,4,3] 39 291 = true :=
  by decide +kernel

lemma ept_check_1126 : epkSearch [8,4,3] 38 292 = true :=
  ept_fork (A:=[8,4,3]) (n:=38) (i:=291) ept_check_1124 ept_check_1125

lemma ept_check_1127 : epkSearch [37,8,4,3] 38 292 = true :=
  by decide +kernel

lemma ept_check_1128 : epkSearch [8,4,3] 37 293 = true :=
  ept_fork (A:=[8,4,3]) (n:=37) (i:=292) ept_check_1126 ept_check_1127

lemma ept_check_1129 : epkSearch [36,8,4,3] 37 293 = true :=
  by decide +kernel

lemma ept_check_1130 : epkSearch [8,4,3] 36 294 = true :=
  ept_fork (A:=[8,4,3]) (n:=36) (i:=293) ept_check_1128 ept_check_1129

lemma ept_check_1131 : epkSearch [35,8,4,3] 36 294 = true :=
  by decide +kernel

lemma ept_check_1132 : epkSearch [8,4,3] 35 295 = true :=
  ept_fork (A:=[8,4,3]) (n:=35) (i:=294) ept_check_1130 ept_check_1131

lemma ept_check_1133 : epkSearch [34,8,4,3] 35 295 = true :=
  by decide +kernel

lemma ept_check_1134 : epkSearch [8,4,3] 34 296 = true :=
  ept_fork (A:=[8,4,3]) (n:=34) (i:=295) ept_check_1132 ept_check_1133

lemma ept_check_1135 : epkSearch [33,8,4,3] 34 296 = true :=
  by decide +kernel

lemma ept_check_1136 : epkSearch [8,4,3] 33 297 = true :=
  ept_fork (A:=[8,4,3]) (n:=33) (i:=296) ept_check_1134 ept_check_1135

lemma ept_check_1137 : epkSearch [32,8,4,3] 33 297 = true :=
  by decide +kernel

lemma ept_check_1138 : epkSearch [8,4,3] 32 298 = true :=
  ept_fork (A:=[8,4,3]) (n:=32) (i:=297) ept_check_1136 ept_check_1137

lemma ept_check_1139 : epkSearch [31,8,4,3] 32 298 = true :=
  by decide +kernel

lemma ept_check_1140 : epkSearch [8,4,3] 31 299 = true :=
  ept_fork (A:=[8,4,3]) (n:=31) (i:=298) ept_check_1138 ept_check_1139

lemma ept_check_1141 : epkSearch [30,8,4,3] 31 299 = true :=
  by decide +kernel

lemma ept_check_1142 : epkSearch [8,4,3] 30 300 = true :=
  ept_fork (A:=[8,4,3]) (n:=30) (i:=299) ept_check_1140 ept_check_1141

lemma ept_check_1143 : epkSearch [29,8,4,3] 30 300 = true :=
  by decide +kernel

lemma ept_check_1144 : epkSearch [8,4,3] 29 301 = true :=
  ept_fork (A:=[8,4,3]) (n:=29) (i:=300) ept_check_1142 ept_check_1143

lemma ept_check_1145 : epkSearch [28,8,4,3] 29 301 = true :=
  by decide +kernel

lemma ept_check_1146 : epkSearch [8,4,3] 28 302 = true :=
  ept_fork (A:=[8,4,3]) (n:=28) (i:=301) ept_check_1144 ept_check_1145

lemma ept_check_1147 : epkSearch [27,8,4,3] 28 302 = true :=
  by decide +kernel

lemma ept_check_1148 : epkSearch [8,4,3] 27 303 = true :=
  ept_fork (A:=[8,4,3]) (n:=27) (i:=302) ept_check_1146 ept_check_1147

lemma ept_check_1149 : epkSearch [26,8,4,3] 27 303 = true :=
  by decide +kernel

lemma ept_check_1150 : epkSearch [8,4,3] 26 304 = true :=
  ept_fork (A:=[8,4,3]) (n:=26) (i:=303) ept_check_1148 ept_check_1149

lemma ept_check_1151 : epkSearch [25,8,4,3] 26 304 = true :=
  by decide +kernel

lemma ept_check_1152 : epkSearch [8,4,3] 25 305 = true :=
  ept_fork (A:=[8,4,3]) (n:=25) (i:=304) ept_check_1150 ept_check_1151

lemma ept_check_1153 : epkSearch [24,8,4,3] 25 305 = true :=
  by decide +kernel

lemma ept_check_1154 : epkSearch [8,4,3] 24 306 = true :=
  ept_fork (A:=[8,4,3]) (n:=24) (i:=305) ept_check_1152 ept_check_1153

lemma ept_check_1155 : epkSearch [23,8,4,3] 24 306 = true :=
  by decide +kernel

lemma ept_check_1156 : epkSearch [8,4,3] 23 307 = true :=
  ept_fork (A:=[8,4,3]) (n:=23) (i:=306) ept_check_1154 ept_check_1155

lemma ept_check_1157 : epkSearch [22,8,4,3] 23 307 = true :=
  by decide +kernel

lemma ept_check_1158 : epkSearch [8,4,3] 22 308 = true :=
  ept_fork (A:=[8,4,3]) (n:=22) (i:=307) ept_check_1156 ept_check_1157

lemma ept_check_1159 : epkSearch [21,8,4,3] 22 308 = true :=
  by decide +kernel

lemma ept_check_1160 : epkSearch [8,4,3] 21 309 = true :=
  ept_fork (A:=[8,4,3]) (n:=21) (i:=308) ept_check_1158 ept_check_1159

lemma ept_check_1161 : epkSearch [20,8,4,3] 21 309 = true :=
  by decide +kernel

lemma ept_check_1162 : epkSearch [8,4,3] 20 310 = true :=
  ept_fork (A:=[8,4,3]) (n:=20) (i:=309) ept_check_1160 ept_check_1161

lemma ept_check_1163 : epkSearch [19,8,4,3] 20 310 = true :=
  by decide +kernel

lemma ept_check_1164 : epkSearch [8,4,3] 19 311 = true :=
  ept_fork (A:=[8,4,3]) (n:=19) (i:=310) ept_check_1162 ept_check_1163

lemma ept_check_1165 : epkSearch [18,8,4,3] 19 311 = true :=
  by decide +kernel

lemma ept_check_1166 : epkSearch [8,4,3] 18 312 = true :=
  ept_fork (A:=[8,4,3]) (n:=18) (i:=311) ept_check_1164 ept_check_1165

lemma ept_check_1167 : epkSearch [17,8,4,3] 18 312 = true :=
  by decide +kernel

lemma ept_check_1168 : epkSearch [8,4,3] 17 313 = true :=
  ept_fork (A:=[8,4,3]) (n:=17) (i:=312) ept_check_1166 ept_check_1167

lemma ept_check_1169 : epkSearch [16,8,4,3] 17 313 = true :=
  by decide +kernel

lemma ept_check_1170 : epkSearch [8,4,3] 16 314 = true :=
  ept_fork (A:=[8,4,3]) (n:=16) (i:=313) ept_check_1168 ept_check_1169

lemma ept_check_1171 : epkSearch [15,8,4,3] 16 314 = true :=
  by decide +kernel

lemma ept_check_1172 : epkSearch [8,4,3] 15 315 = true :=
  ept_fork (A:=[8,4,3]) (n:=15) (i:=314) ept_check_1170 ept_check_1171

lemma ept_check_1173 : epkSearch [14,8,4,3] 15 315 = true :=
  by decide +kernel

lemma ept_check_1174 : epkSearch [8,4,3] 14 316 = true :=
  ept_fork (A:=[8,4,3]) (n:=14) (i:=315) ept_check_1172 ept_check_1173

lemma ept_check_1175 : epkSearch [13,8,4,3] 14 316 = true :=
  by decide +kernel

lemma ept_check_1176 : epkSearch [8,4,3] 13 317 = true :=
  ept_fork (A:=[8,4,3]) (n:=13) (i:=316) ept_check_1174 ept_check_1175

lemma ept_check_1177 : epkSearch [12,8,4,3] 13 317 = true :=
  by decide +kernel

lemma ept_check_1178 : epkSearch [8,4,3] 12 318 = true :=
  ept_fork (A:=[8,4,3]) (n:=12) (i:=317) ept_check_1176 ept_check_1177

lemma ept_check_1179 : epkSearch [11,8,4,3] 12 318 = true :=
  by decide +kernel

lemma ept_check_1180 : epkSearch [8,4,3] 11 319 = true :=
  ept_fork (A:=[8,4,3]) (n:=11) (i:=318) ept_check_1178 ept_check_1179

lemma ept_check_1181 : epkSearch [10,8,4,3] 11 319 = true :=
  by decide +kernel

lemma ept_check_1182 : epkSearch [8,4,3] 10 320 = true :=
  ept_fork (A:=[8,4,3]) (n:=10) (i:=319) ept_check_1180 ept_check_1181

lemma ept_check_1183 : epkSearch [9,8,4,3] 10 320 = true :=
  by decide +kernel

lemma ept_check_1184 : epkSearch [8,4,3] 9 321 = true :=
  ept_fork (A:=[8,4,3]) (n:=9) (i:=320) ept_check_1182 ept_check_1183

lemma ept_check_1185 : epkSearch [4,3] 8 322 = true :=
  ept_fork (A:=[4,3]) (n:=8) (i:=321) ept_check_825 ept_check_1184

lemma ept_check_1186 : epkSearch [7,4,3] 8 322 = true :=
  by decide +kernel

lemma ept_check_1187 : epkSearch [4,3] 7 323 = true :=
  ept_fork (A:=[4,3]) (n:=7) (i:=322) ept_check_1185 ept_check_1186

lemma ept_check_1188 : epkSearch [6,4,3] 7 323 = true :=
  by decide +kernel

lemma ept_check_1189 : epkSearch [4,3] 6 324 = true :=
  ept_fork (A:=[4,3]) (n:=6) (i:=323) ept_check_1187 ept_check_1188

lemma ept_check_1190 : epkSearch [5,4,3] 6 324 = true :=
  by decide +kernel

lemma ept_check_1191 : epkSearch [4,3] 5 325 = true :=
  ept_fork (A:=[4,3]) (n:=5) (i:=324) ept_check_1189 ept_check_1190

lemma ept_check_1192 : epkSearch [3] 4 326 = true :=
  ept_fork (A:=[3]) (n:=4) (i:=325) ept_check_560 ept_check_1191

lemma epk_search_all : epkSearch [] 3 327 = true :=
  ept_fork (A:=[]) (n:=3) (i:=326) ept_check_19 ept_check_1192

section EPPillai
open Polynomial

noncomputable def epRow {N : ℕ} (a : Fin N → ℤ) (r j : ℕ) : ℝ[X] :=
  ∑ i : Fin N, C ((a i : ℝ) * ((13 * i.val + r).choose j : ℝ)) * X ^ i.val

lemma epRow_coeff {N : ℕ} (a : Fin N → ℤ) (r j m : ℕ) :
    (epRow a r j).coeff m =
      (if h : m < N then (a ⟨m, h⟩ : ℝ) else 0) * ((13 * m + r).choose j : ℝ) := by
  rw [epRow, finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨m,h⟩ : Fin N)]
    · rw [coeff_C_mul_X_pow]
      simp
    · intro i _ hi
      have hi' : i.val ≠ m := fun e => hi (Fin.ext e)
      rw [coeff_C_mul_X_pow]
      simp [Ne.symm hi']
    · simp
  · rw [zero_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hi' : i.val ≠ m := by omega
    rw [coeff_C_mul_X_pow]
    simp [Ne.symm hi']

lemma epRow_degree_lt {N : ℕ} (a : Fin N → ℤ) (r j : ℕ) (hN : 0 < N) :
    (epRow a r j).natDegree < N := by
  refine lt_of_le_of_lt (b := N-1) ?_ (by omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [epRow_coeff, dite_eq_right (by omega), zero_mul]

lemma epRow_zero_iff {N : ℕ} (a : Fin N → ℤ) (r : ℕ) :
    epRow a r 0 = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    have hc := epRow_coeff a r 0 i.val
    simp [h, i.isLt] at hc
    change a i = 0
    exact_mod_cast hc.symm
  · intro h
    simp [h, epRow]

lemma epRow_coeff_one {N : ℕ} (a : Fin N → ℤ) (r m : ℕ) :
    (epRow a r 1).coeff m = (epRow a r 0).coeff m * (13 * (m : ℝ) + r) := by
  simp [epRow_coeff]

lemma epRow_degree_one {N : ℕ} (a : Fin N → ℤ) (r : ℕ) :
    (epRow a r 1).natDegree ≤ (epRow a r 0).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [epRow_coeff_one, coeff_eq_zero_of_natDegree_lt hm, zero_mul]

lemma epRow_choose (m j : ℕ) :
    (m.choose (j+1) : ℝ) * (j+1 : ℝ) = (m.choose j : ℝ) * ((m : ℝ) - j) := by
  by_cases h : j ≤ m
  · exact_mod_cast (show (m.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) =
        (m.choose j : ℝ) * ((m : ℝ) - j) by
        rw [← Nat.cast_sub h]
        exact_mod_cast Nat.choose_succ_right_eq m j)
  · rw [Nat.choose_eq_zero_of_lt (show m < j+1 by omega),
        Nat.choose_eq_zero_of_lt (show m < j by omega)]
    simp

lemma epRow_deriv {N : ℕ} (a : Fin N → ℤ) (r j : ℕ) :
    C (13 : ℝ) * X * derivative (epRow a r j) =
    C ((j : ℝ) + 1) * epRow a r (j+1) + C ((j : ℝ) - r) * epRow a r j := by
  ext m
  rw [mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  have h : (X * derivative (epRow a r j)).coeff m = (epRow a r j).coeff m * m := by
    cases m with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative]; simp
  rw [h, epRow_coeff, epRow_coeff]
  have hc := epRow_choose (13*m+r) j
  push_cast at hc
  linear_combination -(if h : m < N then (a ⟨m,h⟩ : ℝ) else 0) * hc

lemma epRow_raise {p : ℝ[X]} {a : ℝ} {k : ℕ}
    (ha : a ≠ 0) (hz : eval a p = 0)
    (h : (X - C a)^k ∣ C (13 : ℝ) * X * derivative p) : (X - C a)^(k+1) ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  have hd : derivative p ≠ 0 := by
    intro he
    rw [eq_C_of_derivative_eq_zero he] at hz
    rw [eval_C] at hz
    exact hp (by rw [eq_C_of_derivative_eq_zero he, hz, map_zero])
  have ht : C (13 : ℝ) * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num)) X_ne_zero
  have hm := (le_rootMultiplicity_iff (mul_ne_zero ht hd)).mpr h
  have hx : ¬ (C (13 : ℝ) * X).IsRoot a := by simp [IsRoot,ha]
  rw [rootMultiplicity_mul (mul_ne_zero ht hd), rootMultiplicity_eq_zero hx,
      derivative_rootMultiplicity_of_root (show p.IsRoot a from hz)] at hm
  have hi := (rootMultiplicity_pos hp).mpr (show p.IsRoot a from hz)
  rw [← le_rootMultiplicity_iff hp]
  omega

lemma epRow_mult {N : ℕ} {a : Fin N → ℤ} {r j k : ℕ}
    (h : ∀ i, i < j+k → eval 1 (epRow a r i) = 0) :
    (X - C (1:ℝ))^k ∣ epRow a r j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    refine epRow_raise one_ne_zero (h j (by omega)) ?_
    rw [epRow_deriv]
    exact dvd_add (dvd_mul_of_dvd_right (ih (j:=j+1) fun i hi => h i (by omega)) _)
      (dvd_mul_of_dvd_right (ih (j:=j) fun i hi => h i (by omega)) _)

lemma epRow_zero_of_vanish {N : ℕ} {a : Fin N → ℤ} {r : ℕ} (hN : 0 < N)
    (h : ∀ i, i < N → eval 1 (epRow a r i) = 0) : a = 0 := by
  rw [← epRow_zero_iff a r]
  by_contra hp
  have hm := epRow_mult (a:=a) (r:=r) (j:=0) (k:=N) (fun i hi => h i (by omega))
  have hd := natDegree_le_of_dvd hm hp
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
  exact (epRow_degree_lt a r 0 hN).not_ge hd

noncomputable def epDet {N : ℕ} (a b : Fin N → ℤ) (i j : ℕ) : ℝ[X] :=
  epRow a 0 i * epRow b 1 j - epRow a 0 j * epRow b 1 i

lemma epDet_nonzero {N : ℕ} {a b : Fin N → ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    epDet a b 0 1 ≠ 0 := by
  let m := (epRow a 0 0).natDegree
  let k := (epRow b 1 0).natDegree
  have ha' : (epRow a 0 0).coeff m ≠ 0 :=
    leadingCoeff_ne_zero.mpr ((epRow_zero_iff a 0).not.mpr ha)
  have hb' : (epRow b 1 0).coeff k ≠ 0 :=
    leadingCoeff_ne_zero.mpr ((epRow_zero_iff b 1).not.mpr hb)
  intro h
  have hz := congrArg (fun p : ℝ[X] => p.coeff (m+k)) h
  change (epDet a b 0 1).coeff (m+k) = (0:ℝ[X]).coeff (m+k) at hz
  rw [epDet, coeff_sub, coeff_zero,
      coeff_mul_add_eq_of_natDegree_le le_rfl (epRow_degree_one b 1),
      coeff_mul_add_eq_of_natDegree_le (epRow_degree_one a 0) le_rfl,
      epRow_coeff_one, epRow_coeff_one] at hz
  have hh : 13 * (k : ℝ) + 1 ≠ 13 * (m : ℝ) + 0 := by
    exact_mod_cast (show 13*k+1 ≠ 13*m+0 by omega)
  apply (mul_ne_zero (mul_ne_zero ha' hb') (sub_ne_zero.mpr hh))
  push_cast at hz
  linear_combination hz

lemma epDet_degree {N : ℕ} (a b : Fin N → ℤ) (hN : 0 < N) :
    (epDet a b 0 1).natDegree + 2 ≤ 2*N := by
  have h₁ := natDegree_sub_le (epRow a 0 0 * epRow b 1 1) (epRow a 0 1 * epRow b 1 0)
  have h₂ := natDegree_mul_le (p := epRow a 0 0) (q := epRow b 1 1)
  have h₃ := natDegree_mul_le (p := epRow a 0 1) (q := epRow b 1 0)
  have h₄ := epRow_degree_lt a 0 0 hN
  have h₅ := epRow_degree_lt a 0 1 hN
  have h₆ := epRow_degree_lt b 1 0 hN
  have h₇ := epRow_degree_lt b 1 1 hN
  unfold epDet
  omega

lemma epDet_deriv {N : ℕ} (a b : Fin N → ℤ) (i j : ℕ) :
    C (13 : ℝ) * X * derivative (epDet a b i j) =
    C ((i : ℝ) + 1) * epDet a b (i+1) j +
    C ((j : ℝ) + 1) * epDet a b i (j+1) +
    C ((i : ℝ) + j - 1) * epDet a b i j := by
  unfold epDet
  rw [map_sub, derivative_mul, derivative_mul]
  have h₁ := epRow_deriv a 0 i
  have h₂ := epRow_deriv b 1 j
  have h₃ := epRow_deriv a 0 j
  have h₄ := epRow_deriv b 1 i
  simp only [Nat.cast_zero, Nat.cast_one, map_add, map_sub, map_one, sub_zero] at *
  linear_combination (epRow b 1 j) * h₁ + (epRow a 0 i) * h₂
    - (epRow b 1 i) * h₃ - (epRow a 0 j) * h₄

lemma epDet_mult {N : ℕ} {a b : Fin N → ℤ} {s z : ℝ} {i j k : ℕ}
    (hs : s ≠ 0)
    (h : ∀ l, l < i+j+k → eval s (epRow a 0 l) + z * eval s (epRow b 1 l) = 0) :
    (X - C s)^k ∣ epDet a b i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    refine epRow_raise hs ?_ ?_
    · simp only [epDet, eval_sub, eval_mul]
      linear_combination eval s (epRow b 1 j) * (h i (by omega))
        - eval s (epRow b 1 i) * (h j (by omega))
    · rw [epDet_deriv]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact dvd_mul_of_dvd_right (ih (i:=i+1) (j:=j) fun l hl => h l (by omega)) _
      · exact dvd_mul_of_dvd_right (ih (i:=i) (j:=j+1) fun l hl => h l (by omega)) _
      · exact dvd_mul_of_dvd_right (ih (i:=i) (j:=j) fun l hl => h l (by omega)) _

lemma epDet_nonvanishing {n : ℕ} (hn : 0 < n) {a b : Fin (4*n) → ℤ}
    (hab : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ l, l < 7*n → eval 1 (epRow a 0 l) + eval 1 (epRow b 1 l) = 0)
    {s z : ℝ} (hs : 1 < s) :
    ∃ j ≤ n, eval s (epRow a 0 j) + z * eval s (epRow b 1 j) ≠ 0 := by
  have ha : a ≠ 0 := by
    intro he
    apply hab.resolve_left (by simp [he])
    refine epRow_zero_of_vanish (r:=1) (by omega) ?_
    intro i hi
    simpa [he, epRow] using h i (by omega)
  have hb : b ≠ 0 := by
    intro he
    apply hab.resolve_right (by simp [he])
    refine epRow_zero_of_vanish (r:=0) (by omega) ?_
    intro i hi
    simpa [he, epRow] using h i (by omega)
  by_contra! hz
  have h₁ : (X - C (1:ℝ))^(7*n-1) ∣ epDet a b 0 1 := by
    apply epDet_mult (z:=1) one_ne_zero
    intro l hl
    simpa using h l (by omega)
  have h₂ : (X - C s)^n ∣ epDet a b 0 1 := by
    exact epDet_mult (z:=z) (zero_lt_one.trans hs).ne' (fun l hl => hz l (by omega))
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hs.ne))
  have hd := natDegree_le_of_dvd (hc.pow.mul_dvd h₁ h₂) (epDet_nonzero ha hb)
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C] at hd
  have hl := epDet_degree a b (by omega)
  omega

lemma epRow_eval {N : ℕ} (a : Fin N → ℤ) (r j : ℕ) (s : ℝ) :
    eval s (epRow a r j) =
      ∑ i : Fin N, (a i : ℝ) * ((13*i.val + r).choose j : ℝ) * s ^ i.val := by
  simp only [epRow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

lemma ep_siegel {n : ℕ} (hn : 0 < n) :
    ∃ a b : Fin (4*n) → ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ i, |(a i : ℝ)| ≤ (2:ℝ)^(420*n)) ∧
      (∀ i, |(b i : ℝ)| ≤ (2:ℝ)^(420*n)) ∧
      (∀ l, l < 7*n → eval 1 (epRow a 0 l) + eval 1 (epRow b 1 l) = 0) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin (7*n)) (Fin (4*n) ⊕ Fin (4*n)) ℤ) :=
    Matrix.seminormedAddCommGroup
  let M : Matrix (Fin (7*n)) (Fin (4*n) ⊕ Fin (4*n)) ℤ :=
    Matrix.of fun j i => ((Sum.elim (fun i : Fin (4*n) => 13*i.val + 0)
      (fun i : Fin (4*n) => 13*i.val + 1) i).choose j.val : ℤ)
  have hc : Fintype.card (Fin (4*n) ⊕ Fin (4*n)) = 8*n := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hm : ‖M‖ ≤ (2:ℝ)^(52*n) := by
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro j i
    have hh : ∀ m : ℕ, m ≤ 52*n → ‖((m.choose j.val : ℕ) : ℤ)‖ ≤ (2:ℝ)^(52*n) := by
      intro m h
      rw [Int.norm_eq_abs, Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.choose_le_two_pow m j.val).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    cases i with
    | inl i => exact hh (13*i.val + 0) (by omega)
    | inr i => exact hh (13*i.val + 1) (by omega)
  obtain ⟨v,hv,hz,hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M
    (by rw [hc, Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  have hx : ((↑(7*n : ℕ) : ℝ) / ((↑(8*n : ℕ) : ℝ) - ↑(7*n : ℕ))) = (↑(7:ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hc, Fintype.card_fin, hx, Real.rpow_natCast] at hb
  have h8 : (↑(8*n : ℕ) : ℝ) ≤ (2:ℝ)^(8*n) := by
    exact_mod_cast ((8*n).lt_two_pow_self).le
  have hb' : ‖v‖ ≤ (2:ℝ)^(420*n) := by
    calc
      ‖v‖ ≤ _ := hb
      _ ≤ ((2:ℝ)^(8*n) * 2^(52*n))^7 := by
        gcongr
        exact max_le (one_le_pow₀ (by norm_num)) hm
      _ = (2:ℝ)^(420*n) := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
  have hvb (i) : |(v i : ℝ)| ≤ (2:ℝ)^(420*n) := by
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm v i).trans hb'
  refine ⟨fun i => v (.inl i), fun i => v (.inr i), ?_,
    fun i => hvb (.inl i), fun i => hvb (.inr i), ?_⟩
  · by_contra! h
    apply hv
    funext j
    cases j with
    | inl i => exact congrFun h.1 i
    | inr i => exact congrFun h.2 i
  · intro j hj
    have he := congrFun hz ⟨j,hj⟩
    simp only [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type, M, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at he
    simp only [epRow_eval, one_pow, mul_one]
    simp_rw [mul_comm _ (v _)] at he
    exact_mod_cast he

lemma ep_taylor_monomial {m M : ℕ} (hm : m ≤ M) (j : ℕ) (z : ℝ) :
    (m.choose j : ℝ) * z^m =
    ∑ t ∈ Finset.range (M+1), (m.choose (j+t) : ℝ) * ((j+t).choose j : ℝ) *
      (z-1)^t * z^j := by
  by_cases hj : j ≤ m
  · have hbin : z^(m-j) =
        ∑ t ∈ Finset.range (M+1), (z-1)^t * ((m-j).choose t : ℝ) := by
      calc
        z^(m-j) = ((z-1)+1)^(m-j) := by rw [sub_add_cancel]
        _ = ∑ t ∈ Finset.range (m-j+1), (z-1)^t * ((m-j).choose t : ℝ) := by
          rw [add_pow]
          simp
        _ = _ := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
          intro t _ ht
          rw [Finset.mem_range] at ht
          simp [Nat.choose_eq_zero_of_lt (show m-j < t by omega)]
    have hp : z^m = z^(m-j)*z^j := by rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hp, hbin, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    have hc : (m.choose (j+t) : ℝ) * ((j+t).choose j : ℝ) =
        (m.choose j : ℝ) * ((m-j).choose t : ℝ) := by
      have hh := Nat.choose_mul (n:=m) (show j ≤ j+t by omega)
      rw [Nat.add_sub_cancel_left] at hh
      exact_mod_cast hh
    rw [hc]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show m < j by omega), Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero ?_
    intro t _
    simp [Nat.choose_eq_zero_of_lt (show m < j+t by omega)]

lemma epRow_taylor {n r : ℕ} (a : Fin (4*n) → ℤ) (hr : r ≤ 1) (j : ℕ) (z : ℝ) :
    z^r * eval (z^13) (epRow a r j) =
    ∑ t ∈ Finset.range (52*n+1), eval 1 (epRow a r (j+t)) * ((j+t).choose j : ℝ) *
      (z-1)^t * z^j := by
  simp only [epRow_eval, one_pow, mul_one, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (52*n+1))]
  refine Finset.sum_congr rfl ?_
  intro i _
  have ht := ep_taylor_monomial (m:=13*i.val+r) (M:=52*n) (by omega) j z
  have he : z ^ r * ((a i : ℝ) * ((13*i.val+r).choose j : ℝ) * (z^13)^i.val) =
      (a i : ℝ) * (((13*i.val+r).choose j : ℝ) * z^(13*i.val+r)) := by
    rw [pow_add, pow_mul]; ring
  rw [he, ht, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  ring

lemma ep_mix_taylor {n : ℕ} (a b : Fin (4*n) → ℤ) (j : ℕ) (z : ℝ) :
    eval (z^13) (epRow a 0 j) + z * eval (z^13) (epRow b 1 j) =
    ∑ t ∈ Finset.range (52*n+1),
      (eval 1 (epRow a 0 (j+t)) + eval 1 (epRow b 1 (j+t))) *
        ((j+t).choose j : ℝ) * (z-1)^t * z^j := by
  have ha := epRow_taylor a (by decide : 0 ≤ 1) j z
  have hb := epRow_taylor b (le_refl 1) j z
  rw [pow_zero, one_mul] at ha
  rw [pow_one] at hb
  simp only [ha, hb, add_mul, Finset.sum_add_distrib]

lemma ep_cast_pow_bound {m M : ℕ} (hm : m ≤ M) :
    (m:ℝ) ≤ (2:ℝ)^M := by
  exact_mod_cast hm.trans M.lt_two_pow_self.le

lemma ep_choose_bound {m M : ℕ} (hm : m ≤ M) (j : ℕ) :
    |(m.choose j : ℝ)| ≤ (2:ℝ)^M := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.choose_le_two_pow m j).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hm)

lemma ep_sum_bound {ι : Type} {s : Finset ι} {f : ι → ℝ} {K L : ℕ} {d : ℝ}
    (hd : 0 ≤ d) (hk : s.card + K ≤ L)
    (hf : ∀ i ∈ s, |f i| ≤ (2:ℝ)^K * d) :
    |∑ i ∈ s, f i| ≤ (2:ℝ)^L * d := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ s.card • ((2:ℝ)^K*d) := Finset.sum_le_card_nsmul _ _ _ hf
    _ = (s.card : ℝ) * (2:ℝ)^K * d := by rw [nsmul_eq_mul, mul_assoc]
    _ ≤ (2:ℝ)^s.card * (2:ℝ)^K * d := by
      gcongr; exact ep_cast_pow_bound le_rfl
    _ ≤ _ := by
      rw [← pow_add]; gcongr; norm_num

lemma ep_linear_bound {n r : ℕ} {a : Fin (4*n) → ℤ}
    (ha : ∀ i, |(a i : ℝ)| ≤ (2:ℝ)^(420*n)) (hr : r ≤ 1) (j : ℕ)
    {k : ℕ} {d : ℝ} (hd : 0 ≤ d) {f : Fin (4*n) → ℝ}
    (hf : ∀ i, |f i| ≤ (2:ℝ)^k * d) :
    |∑ i : Fin (4*n), (a i : ℝ) * ((13*i.val + r).choose j : ℝ) * f i| ≤
      (2:ℝ)^(476*n+k) * d := by
  apply ep_sum_bound (K:=472*n+k) hd (by simp; omega)
  intro i _
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (2:ℝ)^(420*n) * 2^(52*n) * (2^k * d) := by
      gcongr
      · exact ha i
      · exact ep_choose_bound (by omega) _
      · exact hf i
    _ = _ := by
      rw [← mul_assoc, ← pow_add, ← pow_add,
        show 420*n + 52*n + k = 472*n + k by omega]

lemma epRow_one_bound {n r : ℕ} {a : Fin (4*n) → ℤ}
    (ha : ∀ i, |(a i : ℝ)| ≤ (2:ℝ)^(420*n)) (hr : r ≤ 1) (j : ℕ) :
    |eval 1 (epRow a r j)| ≤ (2:ℝ)^(476*n) := by
  rw [epRow_eval]
  simpa only [add_zero, mul_one] using
    ep_linear_bound ha hr j (k:=0) (d:=1) zero_le_one
      (f:=fun i => (1:ℝ)^i.val) (by simp)

lemma epRow_sub_bound {n r : ℕ} {a : Fin (4*n) → ℤ}
    (ha : ∀ i, |(a i : ℝ)| ≤ (2:ℝ)^(420*n)) (hr : r ≤ 1) (j : ℕ)
    {s t : ℝ} (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    |eval s (epRow a r j) - eval t (epRow a r j)| ≤
      (2:ℝ)^(484*n) * |s-t| := by
  rw [epRow_eval, epRow_eval, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [show 484*n = 476*n+8*n by omega]
  apply ep_linear_bound ha hr j (abs_nonneg _)
  intro i
  calc
    |s^i.val - t^i.val| ≤ |s-t| * (i.val:ℝ) * max |s| |t| ^ (i.val-1) :=
      abs_pow_sub_pow_le _ _ _
    _ ≤ |s-t| * (2:ℝ)^(4*n) * 2^(4*n) := by
      have hh := ep_cast_pow_bound i.isLt.le
      gcongr
      exact (pow_le_pow_left₀ (by positivity) (max_le hs ht) _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = _ := by
      rw [show 8*n=4*n+4*n by omega, pow_add]; ring

lemma ep_mix_one_bound {n : ℕ} (hn : 0 < n) {a b : Fin (4*n) → ℤ}
    (ha : ∀ i, |(a i : ℝ)| ≤ (2:ℝ)^(420*n))
    (hb : ∀ i, |(b i : ℝ)| ≤ (2:ℝ)^(420*n)) (j : ℕ) :
    |eval 1 (epRow a 0 j) + eval 1 (epRow b 1 j)| ≤ (2:ℝ)^(477*n) := by
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2:ℝ)^(476*n) + 2^(476*n) := add_le_add
      (epRow_one_bound ha (by decide) j) (epRow_one_bound hb (by decide) j)
    _ = (2:ℝ)^(476*n+1) := by rw [pow_succ]; ring
    _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); omega

lemma ep_mix_taylor_bound {n : ℕ} (hn : 0 < n) {a b : Fin (4*n) → ℤ}
    (ha : ∀ i, |(a i : ℝ)| ≤ (2:ℝ)^(420*n))
    (hb : ∀ i, |(b i : ℝ)| ≤ (2:ℝ)^(420*n))
    (h : ∀ l, l < 7*n → eval 1 (epRow a 0 l) + eval 1 (epRow b 1 l) = 0)
    {j : ℕ} (hj : j ≤ n) {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 2) :
    |eval (z^13) (epRow a 0 j) + z * eval (z^13) (epRow b 1 j)| ≤
    (2:ℝ)^(584*n) * (z-1)^(6*n) := by
  have hz0 : 0 ≤ z-1 := by linarith
  have hz1 : z-1 ≤ 1 := by linarith
  rw [ep_mix_taylor]
  apply ep_sum_bound (K:=531*n) (by positivity) (by rw [Finset.card_range]; omega)
  intro t ht
  rw [Finset.mem_range] at ht
  by_cases hlt : j+t < 7*n
  · rw [h _ hlt, zero_mul, zero_mul, zero_mul, abs_zero]; positivity
  have h₁ := ep_mix_one_bound hn ha hb (j+t)
  have h₂ := ep_choose_bound (m:=j+t) (M:=53*n) (by omega) j
  have h₃ : |(z-1)^t| ≤ (z-1)^(6*n) := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one hz0 hz1 (by omega)
  have h₄ : |z^j| ≤ (2:ℝ)^n := by
    rw [abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) hz' _).trans (pow_le_pow_right₀ (by norm_num) hj)
  rw [abs_mul, abs_mul, abs_mul]
  calc
    _ ≤ (2:ℝ)^(477*n) * 2^(53*n) * (z-1)^(6*n) * 2^n := by gcongr
    _ = _ := by
      rw [← pow_add, show 531*n=477*n+53*n+n by omega, pow_add _ (477*n+53*n)]
      ring

lemma ep_mix_bound {n : ℕ} (hn : 0 < n) {a b : Fin (4*n) → ℤ}
    (ha : ∀ i, |(a i : ℝ)| ≤ (2:ℝ)^(420*n))
    (hb : ∀ i, |(b i : ℝ)| ≤ (2:ℝ)^(420*n))
    (h : ∀ l, l < 7*n → eval 1 (epRow a 0 l) + eval 1 (epRow b 1 l) = 0)
    {j : ℕ} (hj : j ≤ n) {s z : ℝ}
    (hz : 1 ≤ z) (hzs : z^13 ≤ s) (hs : s ≤ 2) :
    |eval s (epRow a 0 j) + z * eval s (epRow b 1 j)| ≤
      (2:ℝ)^(584*n) * ((z-1)^(6*n) + (s-z^13)) := by
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hzz : z ≤ z^13 := by exact le_self_pow₀ hz (by decide)
  have hz' := hzz.trans (hzs.trans hs)
  have hs' : |s| ≤ 2 := by rw [abs_of_nonneg (hz0.trans (hzz.trans hzs))]; exact hs
  have ht' : |z^13| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; exact hzs.trans hs
  have h₁ := epRow_sub_bound ha (by decide : 0 ≤ 1) j hs' ht'
  have h₂ := epRow_sub_bound hb (le_refl 1) j hs' ht'
  rw [abs_of_nonneg (sub_nonneg.mpr hzs)] at h₁ h₂
  have h₃ : (3:ℝ) * 2^(484*n) ≤ (2:ℝ)^(584*n) := by
    calc
      _ ≤ (2:ℝ)^2 * 2^(484*n) := by gcongr; norm_num
      _ ≤ _ := by rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
  rw [mul_add]
  set A := eval s (epRow a 0 j)
  set B := eval s (epRow b 1 j)
  set C₀ := eval (z^13) (epRow a 0 j)
  set D := eval (z^13) (epRow b 1 j)
  calc
    |A+z*B| = |(C₀+z*D) + ((A-C₀) + z*(B-D))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add (ep_mix_taylor_bound hn ha hb h hj hz hz')
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2^(484*n) * (s-z^13) + 2*(2^(484*n) * (s-z^13)) := by
          rw [abs_mul, abs_of_nonneg hz0]
          exact add_le_add h₁ (mul_le_mul hz' h₂ (abs_nonneg _) (by norm_num))
        _ = 3 * 2^(484*n) * (s-z^13) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hzs)

lemma epRow_integral {N : ℕ} (a : Fin N → ℤ) (r j A : ℕ) {B : ℕ} (hB : 0 < B) :
    ∃ p : ℤ, (p:ℝ) = (B:ℝ)^N * eval ((A:ℝ) / B) (epRow a r j) := by
  refine ⟨∑ i : Fin N, a i * ((13*i.val + r).choose j : ℤ) * (A:ℤ)^i.val *
    (B:ℤ)^(N-i.val), ?_⟩
  rw [epRow_eval, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  push_cast
  have he : (B:ℝ)^N = (B:ℝ)^(N-i.val) * (B:ℝ)^i.val := by
    rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
  rw [he, div_pow]
  field_simp

lemma ep_integer_bound {N : ℕ} (a b : Fin N → ℤ) (j A y : ℕ)
    {B x : ℕ} (hB : 0 < B) (hx : 0 < x)
    (h : eval ((A:ℝ) / B) (epRow a 0 j) + ((y:ℝ)/x) * eval ((A:ℝ)/B) (epRow b 1 j) ≠ 0) :
    1 ≤ (x:ℝ) * (B:ℝ)^N *
      |eval ((A:ℝ) / B) (epRow a 0 j) + ((y:ℝ)/x) * eval ((A:ℝ)/B) (epRow b 1 j)| := by
  obtain ⟨p,hp⟩ := epRow_integral a 0 j A hB
  obtain ⟨q,hq⟩ := epRow_integral b 1 j A hB
  have he : (((x:ℤ)*p + (y:ℤ)*q : ℤ) : ℝ) = (x:ℝ) * (B:ℝ)^N *
      (eval ((A:ℝ) / B) (epRow a 0 j) + ((y:ℝ)/x) * eval ((A:ℝ)/B) (epRow b 1 j)) := by
    push_cast
    rw [hp,hq]
    field_simp
  have hn : (x:ℤ)*p + (y:ℤ)*q ≠ 0 := by
    intro ht
    rw [ht, Int.cast_zero] at he
    exact (mul_ne_zero (by positivity) h) he.symm
  have hh : (1:ℝ) ≤ |(((x:ℤ)*p + (y:ℤ)*q : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rwa [he, abs_mul, abs_of_nonneg (show 0 ≤ (x:ℝ) * (B:ℝ)^N by positivity)] at hh

lemma ep_first_term {c B x z : ℝ} {n : ℕ}
    (hc : 1 ≤ c) (hB : 1 ≤ B) (_hx : 0 < x) (hxn : x ≤ B^n)
    (hz : 1 ≤ z) (hz' : z-1 ≤ c/B) :
    x * B^(4*n) * (z-1)^(6*n) ≤ c^(6*n) / B^n := by
  have hd := sub_nonneg.mpr hz
  calc
    _ ≤ B^n * B^(4*n) * (c/B)^(6*n) := by gcongr
    _ = _ := by
      rw [div_pow, ← pow_add, show 6*n=n+4*n+n by omega,
        pow_add B (n+4*n) n]
      field_simp

lemma ep_second_term {c B x s z : ℝ} {n : ℕ}
    (hc : 1 ≤ c) (hB : 1 ≤ B) (hx : 0 < x) (hxn : B^n ≤ x^2)
    (hs : s-z^13 ≤ 1/x^13) :
    x * B^(4*n) * (s-z^13) ≤ c^(6*n) / B^n := by
  calc
    _ ≤ x * B^(4*n) * (1/x^13) := by gcongr
    _ = B^(4*n) / (x^2)^6 := by field_simp
    _ ≤ B^(4*n) / (B^n)^6 := by gcongr
    _ = 1 / B^(2*n) := by
      rw [← pow_mul, show n*6 = 4*n + 2*n by omega, pow_add]
      field_simp
    _ ≤ _ := by
      apply div_le_div₀ (by positivity) (one_le_pow₀ hc) (by positivity)
      exact pow_le_pow_right₀ hB (by omega)

lemma ep_scale_bound {e : ℕ} (he : 585 = e) {c B x s z : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 1 ≤ c) (hB : 1 ≤ B) (hbig : (2:ℝ)^e * c^6 < B)
    (hx : 0 < x) (hxn : x ≤ B^n) (hnx : B^n ≤ x^2)
    (hz : 1 ≤ z) (hz' : z-1 ≤ c/B) (hs : s-z^13 ≤ 1/x^13) :
    x * B^(4*n) * (2^(584*n) * ((z-1)^(6*n) + (s-z^13))) < 1 := by
  have h₁ := ep_first_term hc hB hx hxn hz hz'
  have h₂ := ep_second_term hc hB hx hnx hs
  have hsmall : (2:ℝ)^(584*n) * 2 * c^(6*n) < B^n := by
    calc
      _ = (2:ℝ)^(584*n+1) * c^(6*n) := by rw [pow_succ]
      _ ≤ (2:ℝ)^(e*n) * c^(6*n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by rw [← he]; omega)
      _ = ((2:ℝ)^e * c^6)^n := by rw [mul_pow, pow_mul, pow_mul c]
      _ < _ := pow_lt_pow_left₀ hbig (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg (zero_le_one.trans hc) _)) hn.ne'
  calc
    _ = 2^(584*n) * (x * B^(4*n) * (z-1)^(6*n) + x * B^(4*n) * (s-z^13)) := by ring
    _ ≤ 2^(584*n) * (c^(6*n) / B^n + c^(6*n) / B^n) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (pow_nonneg zero_le_two _)
    _ = 2^(584*n) * 2 * c^(6*n) / B^n := by ring
    _ < 1 := (div_lt_one (by positivity)).mpr hsmall

lemma ep_power_scale {B x : ℕ} (hB : 2 ≤ B) (hx : B < x) :
    ∃ n : ℕ, 0 < n ∧ x ≤ B^n ∧ B^n ≤ x^2 := by
  have hex : ∃ n : ℕ, x ≤ B^n := by
    exact ⟨x, x.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB _)⟩
  let n := Nat.find hex
  have hx' : x ≤ B^n := Nat.find_spec hex
  have hn : 2 ≤ n := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (show 0 < B by omega) (show n ≤ 1 by omega)
    rw [pow_one] at hh
    omega
  have hh : B^(n-1) < x := by
    exact lt_of_not_ge (Nat.find_min hex (show n-1 < n by omega))
  refine ⟨n, by omega, hx', ?_⟩
  calc
    B^n = B^(n-1) * B := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ x*x := Nat.mul_le_mul hh.le hx.le
    _ = _ := (pow_two _).symm

lemma ep_ratio_estimates {A B c x y : ℝ} (hc : 1 ≤ c) (hB : c ≤ B)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : A = B+c) (he : A*x^13 = B*y^13+c) :
    1 < A/B ∧ A/B ≤ 2 ∧ 1 ≤ y/x ∧ (y/x)^13 ≤ A/B ∧ y/x - 1 ≤ c/B ∧
      A/B-(y/x)^13 ≤ 1/x^13 := by
  have hc' : 0 < c := by linarith
  have hB' : 0 < B := hc'.trans_le hB
  have hx' : 0 < x := by linarith
  have hxy : x ≤ y := by
    by_contra! h
    have ht := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hy (by decide : (13:ℕ) ≠ 0)) hB'
    have h₀ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=13) hx) hc'.le
    rw [ha, add_mul] at he
    linarith
  have hz : 1 ≤ y/x := (one_le_div hx').mpr hxy
  have hr : A/B - (y/x)^13 = (c/B)/x^13 := by
    rw [div_pow]
    field_simp
    linarith
  have hne : (y/x)^13 ≤ A/B := sub_nonneg.mp (hr.symm ▸ (by positivity : 0 ≤ (c/B)/x^13))
  refine ⟨(one_lt_div hB').mpr (by linarith), (div_le_iff₀ hB').mpr (by linarith),
    hz, hne, ?_, ?_⟩
  · have hh := (le_self_pow₀ hz (by decide : (13:ℕ) ≠ 0)).trans hne
    rw [ha, add_div, div_self hB'.ne'] at hh
    linarith
  · rw [hr]
    exact div_le_div_of_nonneg_right ((div_le_one hB').mpr hB) (by positivity)

open Filter

lemma ep_no_second {A B c x y : ℕ} (hc : 1 ≤ c) (hB : 2 ≤ B) (hBc : c ≤ B)
    (hbig : 2^585 * c^6 < B) (hx : B < x) (ha : A = B+c)
    (he : A*x^13 = B*y^13+c) : False := by
  obtain ⟨n,hn,h₁,h₂⟩ := ep_power_scale hB hx
  obtain ⟨hs,hs',hz,hzs,hz',hh⟩ := ep_ratio_estimates
    (A:=(A:ℝ)) (B:=(B:ℝ)) (c:=(c:ℝ)) (x:=(x:ℝ)) (y:=(y:ℝ))
    (by exact_mod_cast hc) (by exact_mod_cast hBc) (by exact_mod_cast (show 1 ≤ x by omega))
    (by positivity) (by exact_mod_cast ha) (by exact_mod_cast he)
  obtain ⟨a,b,hab,ha',hb',hv⟩ := ep_siegel hn
  obtain ⟨j,hj,hj'⟩ := epDet_nonvanishing hn hab hv (z:=(y:ℝ)/x) hs
  have hx0 : 0 < x := by omega
  have hB0 : 0 < B := by omega
  have hlow := ep_integer_bound a b j A y hB0 hx0 hj'
  have hupp := ep_mix_bound hn ha' hb' hv hj hz hzs hs'
  generalize he585 : (585:ℕ) = e at hbig
  have hlt := ep_scale_bound he585 (c:=(c:ℝ)) (B:=(B:ℝ)) (x:=(x:ℝ)) hn
    (by exact_mod_cast hc) (by exact_mod_cast (show 1 ≤ B by omega))
    (by exact_mod_cast hbig) (by positivity) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    hz hz' hh
  exact hlt.not_ge (hlow.trans (mul_le_mul_of_nonneg_left hupp (by positivity)))

lemma ep_pow_split {a i m : ℕ} (ha : 2 ≤ a) (hle : a^m ≤ a^i) (hr : i % 13 = m % 13) :
    ∃ x : ℕ, a^i = a^m * x^13 := by
  have hm := (Nat.pow_le_pow_iff_right ha).mp hle
  refine ⟨a^((i-m)/13), ?_⟩
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

lemma ep_bound_class {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (c r s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, i % 13 = r → j % 13 = s → 1 ≤ c → N ≤ a^i →
      a^i ≠ b^j+c := by
  let U := 2^585*c^6
  let T := U + c + 2
  by_cases h : ∃ m l : ℕ, m % 13 = r ∧ l % 13 = s ∧ T ≤ b^l ∧ a^m = b^l + c
  · obtain ⟨m,l,hm,hl,ht,he⟩ := h
    filter_upwards [eventually_gt_atTop (a^m * (b^l)^13 + a^m)] with N hN
    intro i j hi hj hc hle he'
    obtain ⟨x,hx⟩ := ep_pow_split ha (show a^m ≤ a^i by omega) (hi.trans hm.symm)
    obtain ⟨y,hy⟩ := ep_pow_split hb (show b^l ≤ b^j by omega) (hj.trans hl.symm)
    have hxl : b^l < x := by
      by_contra! hxn
      have hh := Nat.mul_le_mul_left (a^m) (Nat.pow_le_pow_left hxn 13)
      omega
    rw [hx,hy] at he'
    change U + c + 2 ≤ b^l at ht
    exact ep_no_second hc (by omega) (by omega) (by omega) hxl he he'
  · filter_upwards [eventually_ge_atTop (T+c)] with N hN
    intro i j hi hj _ hle he'
    exact h ⟨i,j,hi,hj,by omega,he'⟩

lemma ep_bound_directed {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, N ≤ a^i → b^j < a^i → M < a^i - b^j := by
  have hh : ∀ᶠ N : ℕ in atTop, ∀ c : Fin (M+1), ∀ r s : Fin 13, ∀ i j : ℕ,
      i % 13 = r.val → j % 13 = s.val → 1 ≤ c.val → N ≤ a^i → a^i ≠ b^j+c.val := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun r => eventually_all.mpr fun s => ?_
    exact ep_bound_class ha hb c.val r.val s.val
  filter_upwards [hh] with N hN
  intro i j hle hlt
  by_contra! hbad
  exact hN ⟨a^i-b^j,by omega⟩ ⟨i % 13,by omega⟩ ⟨j % 13,by omega⟩ i j rfl rfl
    (by simp; omega) hle (by simp; omega)

theorem ep_power_separation {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (M : ℕ) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ a^i → a^i ≠ b^j → M < Nat.dist (a^i) (b^j) := by
  obtain ⟨N,h₁,h₂⟩ := ((ep_bound_directed ha hb M).and (ep_bound_directed hb ha M)).exists
  refine ⟨N, ?_⟩
  intro i j hle hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Nat.dist_eq_sub_of_le hlt.le]
    exact h₂ j i (hle.trans hlt.le) hlt
  · rw [Nat.dist_eq_sub_of_le_right hgt.le]
    exact h₁ i j hle hgt

end EPPillai

section EPLabelledSlack
open Filter

def epCoins (D : Finset ℕ) (k x : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ Finset.range x).filter (fun a => k ≤ a.2 ∧ a.1 ^ a.2 < x)

def epValue (a : ℕ × ℕ) := a.1 ^ a.2

def epNext (d k x : ℕ) := d ^ (max k (Nat.clog d x))

lemma ep_le_next {d : ℕ} (hd : 3 ≤ d) (k x : ℕ) : x ≤ epNext d k x :=
  (Nat.clog_le_iff_le_pow (show 1 < d by omega)).mp (le_max_right _ _)

lemma ep_exps {d : ℕ} (hd : 3 ≤ d) (k x : ℕ) :
    (Finset.range x).filter (fun i => k ≤ i ∧ d^i < x) =
      Finset.Ico k (max k (Nat.clog d x)) := by
  ext i
  have hh : i < d^i := i.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  have he := Nat.lt_clog_iff_pow_lt (show 1 < d by omega) (x:=x) (y:=i)
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

lemma ep_sum_exact (D : Finset ℕ) (k x : ℕ) (hd : ∀ d ∈ D, 3 ≤ d) :
    (↑(∑ a ∈ epCoins D k x, epValue a) : ℚ) +
      (∑ d ∈ D, (d:ℚ)^k * (d - 1 : ℚ)⁻¹) =
    (x:ℚ) * (∑ d ∈ D, (d - 1 : ℚ)⁻¹) +
      ∑ d ∈ D, ((epNext d k x:ℚ) - x) * (d - 1 : ℚ)⁻¹ := by
  rw [epCoins, Nat.cast_sum, Finset.sum_filter, Finset.sum_product,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d hmem
  have hd' := hd d hmem
  have ht : (d:ℚ)-1 ≠ 0 := by
    have hh : (3:ℚ) ≤ d := by exact_mod_cast hd'
    linarith
  change (∑ i ∈ Finset.range x, if k ≤ i ∧ d^i < x then (↑(d^i:ℕ) : ℚ) else 0) +
    (d:ℚ)^k * (d - 1 : ℚ)⁻¹ = _
  rw [← Finset.sum_filter, ep_exps hd' k x]
  simp only [epNext, Nat.cast_pow]
  have hgeo := geom_sum_Ico_mul (d:ℚ) (le_max_left k (Nat.clog d x))
  field_simp
  linear_combination hgeo

lemma ep_two_bases (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d) (hg : D.gcd id = 1) :
    ∃ a ∈ D, ∃ b ∈ D, ∀ i j : ℕ, 1 < a^i → a^i ≠ b^j := by
  have hne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.gcd_empty] at hg
    contradiction
  obtain ⟨a,ha⟩ := hne
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by have := hd a ha; omega)
  have hb : ∃ b ∈ D, ¬p ∣ b := by
    by_contra! h
    have hp' : p ∣ D.gcd id := Finset.dvd_gcd h
    rw [hg] at hp'
    exact hp.not_dvd_one hp'
  obtain ⟨b,hb,hpb⟩ := hb
  refine ⟨a,ha,b,hb,?_⟩
  intro i j h he
  have hi : i ≠ 0 := by intro hz; simp [hz] at h
  have hpi : p ∣ a^i := dvd_trans hpa (dvd_pow_self _ hi)
  rw [he] at hpi
  exact hpb (hp.dvd_of_dvd_pow hpi)

lemma ep_large_excess (D : Finset ℕ) (k x : ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    {C : ℚ} {K a : ℕ} (ha : a ∈ D) (hK : C * ((a:ℚ)-1) < K)
    (hx : x+K < epNext a k x) :
    C ≤ ∑ d ∈ D, ((epNext d k x:ℚ)-x) * (d - 1 : ℚ)⁻¹ := by
  have hpos : ∀ d ∈ D, 0 < (d:ℚ)-1 := by
    intro d hmem
    have hh : (3:ℚ) ≤ d := by exact_mod_cast hd d hmem
    linarith
  refine le_trans ?_ (Finset.single_le_sum (f:=fun d => ((epNext d k x:ℚ)-x) *
    (d - 1 : ℚ)⁻¹) (fun d hmem => ?_) ha)
  · rw [← div_eq_mul_inv, le_div_iff₀ (hpos a ha)]
    have hh : (x:ℚ) + K < epNext a k x := by exact_mod_cast hx
    linarith
  · have hh : (x:ℚ) ≤ epNext d k x := by exact_mod_cast ep_le_next (hd d hmem) k x
    exact mul_nonneg (sub_nonneg.mpr hh) (inv_nonneg.mpr (hpos d hmem).le)

lemma ep_excess (D : Finset ℕ) (k : ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    (hg : D.gcd id = 1) (C : ℚ) :
    ∀ᶠ x in atTop, C ≤ ∑ d ∈ D, ((epNext d k x:ℚ)-x) * (d - 1 : ℚ)⁻¹ := by
  obtain ⟨a,ha,b,hb,hab⟩ := ep_two_bases D hd hg
  have ha' := hd a ha
  have hb' := hd b hb
  obtain ⟨K,hK⟩ := exists_nat_gt (max (C*((a:ℚ)-1)) (C*((b:ℚ)-1)))
  obtain ⟨N,hN⟩ := ep_power_separation (a:=a) (b:=b) (by omega) (by omega) K
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with x hx hx'
  have hax := ep_le_next ha' k x
  have hbx := ep_le_next hb' k x
  have hdist : K < Nat.dist (epNext a k x) (epNext b k x) :=
    hN _ _ (hx.trans hax) (hab _ _ (hx'.trans_le hax))
  unfold Nat.dist at hdist
  by_cases h : x+K < epNext a k x
  · exact ep_large_excess D k x hd ha ((le_max_left _ _).trans_lt hK) h
  · exact ep_large_excess D k x hd hb ((le_max_right _ _).trans_lt hK) (by omega)

theorem ep_slack (D : Finset ℕ) (k : ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hg : D.gcd id = 1) (M : ℕ) :
    ∀ᶠ x in Filter.atTop, x + M ≤ ∑ a ∈ epCoins D k x, epValue a := by
  filter_upwards [ep_excess D k hd hg
    ((M:ℚ) + ∑ d ∈ D, (d:ℚ)^k * (d - 1 : ℚ)⁻¹)] with x hx
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (x:ℚ))
  have hh : (x:ℚ) + M ≤ (↑(∑ a ∈ epCoins D k x, epValue a) : ℚ) := by
    linarith only [hm, hx, ep_sum_exact D k x hd]
  exact_mod_cast hh

end EPLabelledSlack

section EPBridge
open Filter
open scoped Pointwise

abbrev epLabel := ℕ × ℕ

def epWeight (E : Finset epLabel) : ℕ := ∑ a ∈ E, epValue a

def epFS (E : Finset epLabel) : Set ℕ := {n | ∃ s ⊆ E, epWeight s = n}

lemma ep_mem {D : Finset ℕ} {k x : ℕ} {a : epLabel} (hd : ∀ d ∈ D, 3 ≤ d) :
    a ∈ epCoins D k x ↔ a.1 ∈ D ∧ k ≤ a.2 ∧ epValue a < x := by
  simp only [epCoins, Finset.mem_filter, Finset.mem_product, Finset.mem_range, epValue]
  constructor
  · exact fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩
  · rintro ⟨h,h',hn⟩
    have := hd _ h
    exact ⟨⟨h,(a.2.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)).trans hn⟩,h',hn⟩

lemma ep_mono (D : Finset ℕ) (k : ℕ) {x y : ℕ} (h : x ≤ y) :
    epCoins D k x ⊆ epCoins D k y := by
  intro a ha
  simp only [epCoins, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
  exact ⟨⟨ha.1.1,ha.1.2.trans_le h⟩,ha.2.1,ha.2.2.trans_le h⟩

lemma ep_relation {D : Finset ℕ} {k x n : ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (hn : n < x) :
    n ∈ epFS (epCoins D k x) ↔ n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hm : ∀ a ∈ s, Prod.fst a ∈ D := fun a ha => ((ep_mem hd).mp (hs ha)).1
    rw [epWeight, ← Finset.sum_fiberwise_of_maps_to hm epValue]
    apply Set.finsetSum_mem_finsetSum
    intro d _
    let t := s.filter (fun a => a.1 = d)
    refine ⟨t.image Prod.snd,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact ((ep_mem hd).mp (hs (Finset.mem_filter.mp ha).1)).2.1
    · have inj : Set.InjOn Prod.snd (↑t : Set epLabel) := by
        intro a ha b hb he
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro a ha
      rw [epValue, (Finset.mem_filter.mp ha).2]
  · intro hn'
    obtain ⟨g,hg,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hn'
    have hw : ∀ d ∈ D, ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = g d :=
      fun d h => hg h
    choose! s hs he using hw
    let t (d : ℕ) : Finset epLabel := (s d).image (Prod.mk d)
    have ht : ∀ d, ∀ a ∈ t d, a.1 = d ∧ a.2 ∈ s d := by
      intro d a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨rfl,hi⟩
    have hdis : (↑D : Set ℕ).PairwiseDisjoint t := by
      intro d _ e _ hne
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      exact hne ((ht d a ha).1.symm.trans (ht e a hb).1)
    have hw' : epWeight (D.biUnion t) = ∑ d ∈ D, g d := by
      rw [epWeight, Finset.sum_biUnion hdis]
      apply Finset.sum_congr rfl
      intro d h
      rw [show t d = (s d).image (Prod.mk d) from rfl, Finset.sum_image (show Set.InjOn (Prod.mk d) (↑(s d) : Set ℕ)
        from fun i _ j _ h' => (Prod.mk.inj h').2)]
      exact he d h
    refine ⟨D.biUnion t,?_,hw'⟩
    intro a ha
    have hle : epValue a ≤ epWeight (D.biUnion t) :=
      Finset.single_le_sum (f:=epValue) (fun _ _ => Nat.zero_le _) ha
    obtain ⟨d,h,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨h',ha⟩ := ht d a ha
    rw [ep_mem hd, h']
    exact ⟨h,hs d h _ ha,hle.trans_lt (hw'.trans_lt hn)⟩

lemma ep_weight_mono {E F : Finset epLabel} (h : E ⊆ F) : epWeight E ≤ epWeight F :=
  Finset.sum_le_sum_of_subset h

lemma ep_join {E F : Finset epLabel} (h : E ⊆ F) {m n : ℕ}
    (hm : m ∈ epFS E) (hn : n ∈ epFS (F \ E)) : m + n ∈ epFS F := by
  obtain ⟨s,hs,rfl⟩ := hm
  obtain ⟨t,ht,rfl⟩ := hn
  refine ⟨s ∪ t,Finset.union_subset (hs.trans h) (ht.trans Finset.sdiff_subset),?_⟩
  exact Finset.sum_union (Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_sdiff.mp (ht hb)).2 (hs ha))

end EPBridge

section EPGWeights
open Finset
open scoped Pointwise

abbrev epgWeight := Finset epLabel → ℝ

def epgWords (E : Finset epLabel) (t : ℤ) :=
  E.powerset.filter (fun U => (epWeight U:ℤ) = t)

noncomputable def epgM (w : epgWeight) (E : Finset epLabel) (t : ℤ) :=
  ∑ U ∈ epgWords E t, w U

def epgCut (D : Finset ℕ) (i : ℕ) := epCoins D 0 (2^i)

noncomputable def epgR (w : epgWeight) (D : Finset ℕ) (A : Finset epLabel) (t : ℤ) :=
  epgM w (epCoins D 0 (t.toNat + 1) \ A) t

lemma epg_mem {E U : Finset epLabel} {t : ℤ} :
    U ∈ epgWords E t ↔ U ⊆ E ∧ (epWeight U:ℤ) = t := by
  simp [epgWords]

lemma epg_nonneg {w : epgWeight} (hw : ∀ S, 0 ≤ w S) (E : Finset epLabel) (t : ℤ) :
    0 ≤ epgM w E t := sum_nonneg (fun _ _ => hw _)

lemma epg_mono {w : epgWeight} (hw : ∀ S, 0 ≤ w S) {E F : Finset epLabel}
    (h : E ⊆ F) (t : ℤ) : epgM w E t ≤ epgM w F t := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun S _ _ => hw S)
  intro U hu
  rw [epg_mem] at hu ⊢
  exact ⟨hu.1.trans h, hu.2⟩

lemma epg_cast_sub {E F : Finset epLabel} (h : E ⊆ F) :
    (epWeight (F \ E) : ℤ) = (epWeight F:ℤ) - epWeight E := by
  have ha : epWeight (F \ E) + epWeight E = epWeight F := sum_sdiff h
  omega

lemma epg_low {E U : Finset epLabel} (h : U ⊆ E) (x : ℕ)
    (hx : epWeight U < x) (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    (he : ∀ p ∈ E, p.1 ∈ D) : U ⊆ epCoins D 0 x := by
  intro p hp
  have hle : epValue p ≤ epWeight U := single_le_sum (f:=epValue) (fun _ _ => Nat.zero_le _) hp
  exact (ep_mem hd).mpr ⟨he _ (h hp), Nat.zero_le _, hle.trans_lt hx⟩

lemma epg_stable {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    {t : ℤ} {A E : Finset epLabel} (he : ∀ p ∈ E, p.1 ∈ D)
    (hx : epCoins D 0 (t.toNat+1) ⊆ E) (w : epgWeight) :
    epgM w (E \ A) t = epgR w D A t := by
  have heq : epgWords (E \ A) t = epgWords (epCoins D 0 (t.toNat+1) \ A) t := by
    ext U
    simp only [epg_mem]
    constructor
    · rintro ⟨hu,hv⟩
      have hh := epg_low (hu.trans sdiff_subset) (t.toNat+1) (by omega) D hd he
      exact ⟨fun p hp => mem_sdiff.mpr ⟨hh hp,(mem_sdiff.mp (hu hp)).2⟩,hv⟩
    · exact fun ⟨hu,hv⟩ => ⟨hu.trans (sdiff_subset_sdiff hx (Subset.refl _)),hv⟩
  unfold epgR epgM
  rw [heq]

lemma epg_stable_empty {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    {t : ℤ} {i : ℕ} (ht : t < (2:ℤ)^i) (w : epgWeight) :
    epgM w (epgCut D i) t = epgR w D ∅ t := by
  have he : ∀ p ∈ epgCut D i, p.1 ∈ D := fun _ hp => ((ep_mem hd).mp hp).1
  have hx : t.toNat+1 ≤ 2^i := by
    have hh : t < ((2^i:ℕ):ℤ) := by simpa using ht
    have : 0 < (2:ℕ)^i := by positivity
    omega
  simpa using epg_stable (t:=t) (A:=∅) hd he (ep_mono D 0 hx) w

lemma epg_cut_mono (D : Finset ℕ) : Monotone (epgCut D) :=
  fun _ _ h => ep_mono D 0 (Nat.pow_le_pow_right (by decide : 0 < 2) h)

lemma epg_cut_zero {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) : epgCut D 0 = ∅ := by
  ext p
  simp only [epgCut,ep_mem hd,notMem_empty,iff_false]
  rintro ⟨hp,_,hv⟩
  have hh : 0 < epValue p := Nat.pow_pos (by have := hd p.1 hp; omega)
  simp at hv
  omega

lemma epg_cut_all {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (i : ℕ) : ∀ p ∈ epgCut D i, p.1 ∈ D := fun _ hp => ((ep_mem hd).mp hp).1

lemma epg_sdiff_eq {E U V : Finset epLabel} (hu : U ⊆ E) (hv : Disjoint V E) :
    (U ∪ V) \ E = V := by
  ext p
  simp only [mem_sdiff,mem_union]
  have h1 : p ∈ U → p ∈ E := fun h => hu h
  have h2 : p ∈ V → p ∉ E := fun h => disjoint_left.mp hv h
  tauto

lemma epg_inter_eq {E U V : Finset epLabel} (hu : U ⊆ E) (hv : Disjoint V E) :
    (U ∪ V) ∩ E = U := by
  ext p
  simp only [mem_inter,mem_union]
  have h1 : p ∈ U → p ∈ E := fun h => hu h
  have h2 : p ∈ V → p ∉ E := fun h => disjoint_left.mp hv h
  tauto

lemma epg_join {E F U V : Finset epLabel} {t : ℤ} (h : E ⊆ F)
    (hv : V ⊆ F \ E) (hu : U ∈ epgWords E (t-epWeight V)) :
    U ∪ V ∈ epgWords F t := by
  rw [epg_mem] at hu ⊢
  have hdis : Disjoint U V := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact (mem_sdiff.mp (hv hp')).2 (hu.1 hp)
  have he : epWeight (U ∪ V) = epWeight U + epWeight V := sum_union hdis
  exact ⟨union_subset (hu.1.trans h) (hv.trans sdiff_subset),by omega⟩

lemma epg_sum_split {E F : Finset epLabel} (h : E ⊆ F) (t : ℤ) (w : epgWeight) :
    epgM w F t =
      ∑ V ∈ (F \ E).powerset, ∑ U ∈ epgWords E (t - epWeight V), w (U ∪ V) := by
  rw [epgM, sum_sigma']
  symm
  refine sum_bij' (fun p _ => p.2 ∪ p.1)
    (fun W _ => ⟨W \ E, W ∩ E⟩)
    (fun p hp => ?_) (fun W hW => ?_) (fun p hp => ?_) (fun W hW => ?_) (fun p hp => rfl)
  · obtain ⟨hv,hu⟩ := mem_sigma.mp hp
    exact epg_join h (mem_powerset.mp hv) hu
  · rw [mem_sigma,mem_powerset,epg_mem]
    rw [epg_mem] at hW
    refine ⟨?_, inter_subset_right, ?_⟩
    · intro p hp
      exact mem_sdiff.mpr ⟨hW.1 (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
    have he : epWeight (W \ E) + epWeight (W ∩ E) = epWeight W := by
      have hd : Disjoint (W \ E) (W ∩ E) := disjoint_left.mpr fun p hp hp' =>
        (mem_sdiff.mp hp).2 (mem_inter.mp hp').2
      have he : (W \ E) ∪ (W ∩ E) = W := by ext; simp
      unfold epWeight
      rw [← sum_union hd,he]
    dsimp
    omega
  · obtain ⟨hv,hu⟩ := mem_sigma.mp hp
    have hv' := mem_powerset.mp hv
    have hu' := (epg_mem.mp hu).1
    have hdis : Disjoint p.1 E := disjoint_left.mpr fun _ hp => (mem_sdiff.mp (hv' hp)).2
    exact Sigma.ext (epg_sdiff_eq hu' hdis) (heq_of_eq (epg_inter_eq hu' hdis))
  · dsimp
    ext
    simp

lemma epg_reflect {E : Finset epLabel} (w : epgWeight) (t : ℤ) :
    epgM w E ((epWeight E:ℤ)-t) = ∑ U ∈ epgWords E t, w (E \ U) := by
  symm
  refine sum_bij' (fun U _ => E \ U) (fun U _ => E \ U)
    (fun U hu => ?_) (fun U hu => ?_) (fun U hu => ?_) (fun U hu => ?_) (fun U hu => rfl)
  · rw [epg_mem] at hu ⊢
    exact ⟨sdiff_subset,by rw [epg_cast_sub hu.1,hu.2]⟩
  · rw [epg_mem] at hu ⊢
    exact ⟨sdiff_subset,by rw [epg_cast_sub hu.1,hu.2]; omega⟩
  · exact Finset.sdiff_sdiff_eq_self (epg_mem.mp hu).1
  · exact Finset.sdiff_sdiff_eq_self (epg_mem.mp hu).1

end EPGWeights

section EPGShell
open Finset

variable {D : Finset ℕ}
def epgBand (D : Finset ℕ) (i : ℕ) := epgCut D (i+1) \ epgCut D i

lemma epg_band {i : ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {p : epLabel} :
    p ∈ epgBand D i ↔ p.1 ∈ D ∧ 2^i ≤ epValue p ∧ epValue p < 2^(i+1) := by
  simp only [epgBand,mem_sdiff,epgCut,ep_mem hd,zero_le,true_and,not_and,not_lt]
  tauto

lemma epg_band_card (hd : ∀ d ∈ D, 3 ≤ d) (i : ℕ) :
    (epgBand D i).card ≤ D.card := by
  have hh {d a b : ℕ} (h : 3 ≤ d)
      (ha : 2^i ≤ d^a) (hb : d^b < 2^(i+1)) : b ≤ a := by
    by_contra! h'
    have h₁ : d^(a+1) ≤ d^b := Nat.pow_le_pow_right (by omega) h'
    rw [pow_succ] at hb h₁
    exact hb.not_ge ((Nat.mul_le_mul ha (show 2 ≤ d by omega)).trans h₁)
  have he : Set.InjOn Prod.fst (↑(epgBand D i) : Set epLabel) := by
    rintro ⟨d,a⟩ ha ⟨e,b⟩ hb hde
    change d = e at hde
    subst e
    obtain ⟨hd',ha₁,ha₂⟩ := (epg_band hd).mp ha
    obtain ⟨_,hb₁,hb₂⟩ := (epg_band hd).mp hb
    exact Prod.ext rfl (le_antisymm (hh (hd _ hd') hb₁ ha₂) (hh (hd _ hd') ha₁ hb₂))
  rw [← card_image_iff.mpr he]
  apply card_le_card
  intro d hd'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd'
  exact ((epg_band hd).mp hp).1

lemma epg_band_eq (D : Finset ℕ) (i : ℕ) :
    epgCut D i ∪ epgBand D i = epgCut D (i+1) :=
  union_sdiff_of_subset (epg_cut_mono D (Nat.le_succ i))

lemma epg_cut_up (hd : ∀ d ∈ D, 3 ≤ d) (i : ℕ) :
    epWeight (epgCut D i) ≤ (2 * D.card) * 2^i := by
  induction i with
  | zero => simp [epg_cut_zero hd,epWeight]
  | succ i ih =>
    have h1 : epWeight (epgBand D i) ≤ D.card * 2^(i+1) := by
      exact le_trans (sum_le_card_nsmul _ _ _ (fun p hp => ((epg_band hd).mp hp).2.2.le))
        (by simpa using Nat.mul_le_mul_right (2^(i+1)) (epg_band_card hd i))
    have h2 : epWeight (epgBand D i) + epWeight (epgCut D i) = epWeight (epgCut D (i+1)) :=
      sum_sdiff (epg_cut_mono D (Nat.le_succ i))
    rw [← h2]
    exact (Nat.add_le_add h1 ih).trans (by rw [pow_succ]; exact le_of_eq (by ring))

lemma epg_cut_low (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (i : ℕ) :
    2^i ≤ epWeight (epgCut D i) + 1 := by
  have hi : (1:ℚ) ≤ ↑(2^i:ℕ) := by
    exact_mod_cast (show 1 ≤ (2:ℕ)^i from Nat.one_le_of_lt (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hi)
  have h2 : 0 ≤ ∑ d ∈ D, ((epNext d 0 (2^i):ℚ) - ↑(2^i:ℕ)) * (d - 1 : ℚ)⁻¹ := by
    apply sum_nonneg
    intro d hm
    have hh := hd d hm
    have h3 : (3:ℚ) ≤ d := by exact_mod_cast hh
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ep_le_next hh 0 (2^i)))
      (inv_nonneg.mpr (by linarith))
  have h3 := ep_sum_exact D 0 (2^i) hd
  simp only [pow_zero,one_mul] at h3
  apply (Nat.cast_le (α:=ℚ)).mp
  unfold epgCut epWeight
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h1,h2,h3]

def epgCross (D : Finset ℕ) (d i : ℕ) (U : Finset epLabel) :=
  epWeight (U ∩ epgCut D i) < 2*d ∧ 2*d ≤ epWeight (U ∩ epgCut D (i+1))

lemma epg_cross_exists (hd : ∀ d ∈ D, 3 ≤ d) {j d : ℕ} (hd' : 0 < d)
    {U : Finset epLabel} (hu : U ⊆ epgCut D j) (hn : 2*d ≤ epWeight U) :
    ∃ i ∈ range j, epgCross D d i U := by
  let s i := epWeight (U ∩ epgCut D i)
  have h0 : s 0 = 0 := by simp [s,epg_cut_zero hd,epWeight]
  have hj : 2*d ≤ s j := by simpa [s,inter_eq_left.mpr hu] using hn
  have hh : ∃ i, 2*d ≤ s i := ⟨j,hj⟩
  have hb := Nat.find_min' hh hj
  have hp := Nat.find_spec hh
  cases h : Nat.find hh with
  | zero => rw [h,h0] at hp; omega
  | succ i =>
    have hl := Nat.find_min hh (show i < Nat.find hh by omega)
    rw [h] at hp hb
    exact ⟨i,mem_range.mpr hb,lt_of_not_ge hl,hp⟩

lemma epg_margins (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    {i d : ℕ} {U : Finset epLabel} (hu : U ⊆ epgCut D (i+1))
    (h1 : epWeight (U ∩ epgCut D i) < 2*d) (h2 : 2*d ≤ epWeight U) :
    2^(i+1) ≤ (8:ℤ)*(epWeight U - (d:ℤ)) ∧
    2^(i+1) ≤ (8:ℤ)*((epWeight (epgCut D (i+1)):ℤ) - (epWeight U - (d:ℤ))) := by
  have hd' : 0 < d := by omega
  have hsum : epWeight (U ∩ epgCut D i) + epWeight (U \ epgCut D i) = epWeight U := by
    have hb : Disjoint (U ∩ epgCut D i) (U \ epgCut D i) :=
      disjoint_left.mpr fun p hp hp' => (mem_sdiff.mp hp').2 (mem_inter.mp hp).2
    have he : (U ∩ epgCut D i) ∪ (U \ epgCut D i) = U := by ext; simp
    unfold epWeight
    rw [← sum_union hb,he]
  have h3 : 2^i ≤ epWeight (U \ epgCut D i) := by
    have hne : (U \ epgCut D i).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,show epWeight ∅ = 0 by simp [epWeight]] at hsum
      omega
    obtain ⟨p,hp⟩ := hne
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    have he := ((epg_band hd).mp (mem_sdiff.mpr ⟨hu ha,hb⟩)).2.1
    exact he.trans (single_le_sum (f:=epValue) (fun _ _ => Nat.zero_le _) hp)
  have h4 : epWeight (U \ epgCut D i) + epWeight (epgCut D i) ≤
      epWeight (epgCut D (i+1)) := by
    have h := ep_weight_mono (show U \ epgCut D i ⊆ epgBand D i from
      fun _ hp => mem_sdiff.mpr ⟨hu (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
    have he : epWeight (epgBand D i)+epWeight (epgCut D i) = epWeight (epgCut D (i+1)) :=
      sum_sdiff (epg_cut_mono D (Nat.le_succ i))
    omega
  have h5 := epg_cut_low hd hs i
  have h6 := ep_weight_mono hu
  rw [show (2:ℤ)^(i+1) = ((2^i:ℕ):ℤ)*2 by push_cast; ring]
  omega

end EPGShell

section EPGCross
open Finset
open scoped Classical

structure epgRegular (D : Finset ℕ) (w : epgWeight) (A : ℝ) : Prop where
  one : 1 ≤ A
  pos : ∀ S, 0 < w S
  high : ∀ i U V, U ⊆ epgCut D i → Disjoint V (epgCut D i) →
      w (U ∪ V) ≤ A * (w U * w V)
  low : ∀ i U V, U ⊆ epgCut D i → Disjoint V (epgCut D i) →
      w U * w V ≤ A * w (U ∪ V)
  flip : ∀ i U, U ⊆ epgCut D i → w U ≤ A * w (epgCut D i \ U)
  band : ∀ i, ∑ V ∈ (epgBand D i).powerset, w V ≤ A

structure epgRates (D : Finset ℕ) (w : epgWeight) (q L C : ℝ) : Prop where
  one : 1 ≤ C
  lo : 1 < L
  hi : 1 < q
  upper : ∀ i t, t < (2:ℤ)^i → epgR w D ∅ t ≤ C * (L*q)^i
  lower : ∀ i t, (2:ℤ)^i ≤ 8 * t → (2:ℤ)^i ≤ 8 * ((epWeight (epgCut D i):ℤ)-t) →
      L^i ≤ C * epgM w (epgCut D i) t

def epgMatching (D : Finset ℕ) (w : epgWeight) :=
  ∀ q : ℝ, 1 < q → ∃ L C, epgRates D w q L C

variable {D : Finset ℕ} {w : epgWeight} {q L C A : ℝ}

lemma epgRegular.nonneg (h : epgRegular D w A) (S : Finset epLabel) : 0 ≤ w S := (h.pos _).le
lemma epgRegular.Apos (h : epgRegular D w A) : 0 < A := zero_lt_one.trans_le h.one
lemma epgRates.Lpos (h : epgRates D w q L C) : 0 < L := zero_lt_one.trans h.lo
lemma epgRates.Cpos (h : epgRates D w q L C) : 0 < C := zero_lt_one.trans_le h.one
lemma epgRates.qpos (h : epgRates D w q L C) : 0 < q := zero_lt_one.trans h.hi

lemma epg_flip (hw : epgRegular D w A) (i : ℕ) (t : ℤ) :
    epgM w (epgCut D i) t ≤ A * epgM w (epgCut D i) ((epWeight (epgCut D i):ℤ) - t) := by
  rw [epg_reflect,epgM,mul_sum]
  exact sum_le_sum fun U hu => hw.flip _ U (epg_mem.mp hu).1

lemma epg_past (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hr : epgRates D w q L C) {s : ℤ} {m : ℕ} (hs : s < (2:ℤ)^m) (i : ℕ) :
    epgM w (epgCut D i) s ≤ C * (L*q)^m := by
  apply le_trans _ (hr.upper m s hs)
  rw [← epg_stable_empty hd (i:=max i m)
    (hs.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)))]
  exact epg_mono hw.nonneg (epg_cut_mono D (le_max_left _ _)) _

noncomputable def epgMark (w : epgWeight) (D : Finset ℕ) (d i : ℕ) : epgWeight :=
  fun S => if epgCross D d i S then w S else 0

lemma epg_mark_nonneg (hw : epgRegular D w A) (d i : ℕ) (U : Finset epLabel) :
    0 ≤ epgMark w D d i U := by
  unfold epgMark
  split
  · exact hw.nonneg _
  · exact le_rfl

lemma epg_mark_upper (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hr : epgRates D w q L C) {d m : ℕ} (hm : d < 2^(m+1)) (i : ℕ) (t : ℤ) :
    epgM (epgMark w D d i) (epgCut D (i+1)) t ≤ A^2 * C * (L*q)^(m+2) := by
  have ha := hw.Apos
  have hc := hr.Cpos
  have hl := hr.Lpos
  have hq := hr.qpos
  rw [epg_sum_split (epg_cut_mono D (Nat.le_succ i))]
  calc
    _ ≤ ∑ V ∈ (epgBand D i).powerset, w V * (A * (C * (L*q)^(m+2))) := by
      apply sum_le_sum
      intro V hv
      have hv' : Disjoint V (epgCut D i) :=
        disjoint_left.mpr fun _ hp => (mem_sdiff.mp ((mem_powerset.mp hv) hp)).2
      let s := t - epWeight V
      have hwv := hw.nonneg V
      by_cases hs : s < (2:ℤ)^(m+2)
      · apply le_trans _ (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (epg_past hd hw hr hs i) ha.le) hwv)
        rw [epgM,mul_sum,mul_sum]
        apply sum_le_sum
        intro U hu
        unfold epgMark
        split
        · exact (hw.high i U V (epg_mem.mp hu).1 hv').trans_eq (by ring)
        · exact mul_nonneg hwv (mul_nonneg ha.le (hw.nonneg _))
      · apply le_trans (b:=0) _ (by positivity)
        apply sum_nonpos
        intro U hu
        obtain ⟨hu₁,hu₂⟩ := epg_mem.mp hu
        have hno : ¬ epgCross D d i (U ∪ V) := by
          intro h
          have hh := h.1
          rw [epg_inter_eq hu₁ hv'] at hh
          have hp : (2:ℤ)^(m+2) = ((2^(m+1):ℕ):ℤ)*2 := by push_cast; ring
          unfold s at hs
          omega
        simp [epgMark,hno]
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hw.band i) (by positivity :
        0 ≤ A * (C * (L*q)^(m+2)))).trans_eq (by ring)

noncomputable def epgLoss (A C L q : ℝ) (m i : ℕ) :=
  A^2 * C^2 * (L*q)^(m+2) / L^(i+1)

lemma epg_loss_nonneg (_hw : epgRegular D w A) (hr : epgRates D w q L C) (m i : ℕ) :
    0 ≤ epgLoss A C L q m i := by
  have hl := hr.Lpos
  have hq := hr.qpos
  unfold epgLoss
  positivity

lemma epg_mark_local (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hr : epgRates D w q L C) {d m : ℕ} (hm : d < 2^(m+1))
    (i : ℕ) (t : ℤ) :
    epgM (epgMark w D d i) (epgCut D (i+1)) t ≤
      epgLoss A C L q m i * epgM w (epgCut D (i+1)) (t-d) := by
  have hnn := mul_nonneg (epg_loss_nonneg hw hr m i)
    (epg_nonneg hw.nonneg (epgCut D (i+1)) (t-d))
  by_cases h : ∃ U ∈ epgWords (epgCut D (i+1)) t, epgCross D d i U
  · obtain ⟨U,hu,h⟩ := h
    obtain ⟨hU,rfl⟩ := epg_mem.mp hu
    have hh := h.2
    rw [inter_eq_left.mpr hU] at hh
    obtain ⟨hm₁,hm₂⟩ := epg_margins hd hs hU h.1 hh
    have hlow := hr.lower (i+1) _ hm₁ hm₂
    have hl := hr.Lpos
    have hq := hr.qpos
    apply (epg_mark_upper hd hw hr hm i _).trans
    unfold epgLoss
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < L^(i+1))]
    exact (mul_le_mul_of_nonneg_left hlow
      (by have hc := hr.Cpos; positivity : 0 ≤ A^2 * C * (L*q)^(m+2))).trans_eq (by ring)
  · push Not at h
    apply le_trans _ hnn
    exact sum_nonpos fun U hu => by simp [epgMark,h U hu]

end EPGCross

section EPGGlobal
open Finset
open scoped Classical

variable {D : Finset ℕ} {w : epgWeight} {q L C A : ℝ}

lemma epg_mark_join {d i : ℕ} {U V : Finset epLabel}
    (hu : U ⊆ epgCut D (i+1)) (hv : Disjoint V (epgCut D (i+1))) :
    epgCross D d i (U ∪ V) ↔ epgCross D d i U := by
  have hh : (U ∪ V) ∩ epgCut D i = U ∩ epgCut D i := by
    ext p
    have h' : p ∈ V → p ∉ epgCut D i :=
      fun h hi => disjoint_left.mp hv h (epg_cut_mono D (Nat.le_succ i) hi)
    simp only [mem_inter,mem_union]
    tauto
  unfold epgCross
  rw [hh,epg_inter_eq hu hv,inter_eq_left.mpr hu]

lemma epg_mark_global (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hr : epgRates D w q L C) {d m : ℕ} (hm : d < 2^(m+1))
    {i j : ℕ} (hij : i < j) (t : ℤ) :
    epgM (epgMark w D d i) (epgCut D j) t ≤
      A^2 * epgLoss A C L q m i * epgM w (epgCut D j) (t-d) := by
  have ha := hw.Apos
  have hl := epg_loss_nonneg hw hr m i
  have hi := epg_cut_mono D (show i+1 ≤ j from hij)
  rw [epg_sum_split hi,epg_sum_split hi,mul_sum]
  apply sum_le_sum
  intro V hv
  have hv' : Disjoint V (epgCut D (i+1)) :=
    disjoint_left.mpr fun _ hp => (mem_sdiff.mp ((mem_powerset.mp hv) hp)).2
  have hv₀ := hw.pos V
  have hsub : t - d - epWeight V = t - epWeight V - d := by omega
  rw [hsub]
  let s := t - epWeight V
  calc
    _ ≤ A * (epgM (epgMark w D d i) (epgCut D (i+1)) s * w V) := by
      rw [epgM,sum_mul,mul_sum]
      apply sum_le_sum
      intro U hu
      have hu' := (epg_mem.mp hu).1
      unfold epgMark
      rw [if_congr (epg_mark_join hu' hv') rfl rfl]
      split
      · exact hw.high _ _ _ hu' hv'
      · simp
    _ ≤ A * ((epgLoss A C L q m i * epgM w (epgCut D (i+1)) (s-d)) * w V) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (epg_mark_local hd hs hw hr hm i s) hv₀.le) ha.le
    _ = A * epgLoss A C L q m i * (epgM w (epgCut D (i+1)) (s-d) * w V) := by ring
    _ ≤ _ := by
      rw [epgM,sum_mul,mul_sum,mul_sum]
      apply sum_le_sum
      intro U hu
      exact (mul_le_mul_of_nonneg_left (hw.low _ _ _ (epg_mem.mp hu).1 hv')
        (mul_nonneg ha.le hl)).trans_eq (by ring)

lemma epg_cross_level (hd : ∀ d ∈ D, 3 ≤ d) {m d i N : ℕ} (hm : 2^m ≤ d)
    (hN : 2 * D.card ≤ 2^N) {U : Finset epLabel} (h : epgCross D d i U) :
    m - N ≤ i := by
  have h1 := h.2.trans ((ep_weight_mono inter_subset_right).trans (epg_cut_up hd (i+1)))
  have h2 : (2:ℕ)^(m+1) ≤ 2^(N+(i+1)) := by
    rw [pow_succ,pow_add,mul_comm (2^m)]
    exact (Nat.mul_le_mul_left 2 hm).trans (h1.trans (Nat.mul_le_mul_right _ hN))
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h2
  omega

lemma epg_cross_cover (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    {m d N : ℕ} (hm : 2^m ≤ d) (hN : 2 * D.card ≤ 2^N)
    (j : ℕ) {t : ℤ} (ht : 2 * (d:ℤ) ≤ t) :
    epgM w (epgCut D j) t ≤
      ∑ i ∈ Ico (m-N) j, epgM (epgMark w D d i) (epgCut D j) t := by
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hm
  unfold epgM
  rw [sum_comm]
  apply sum_le_sum
  intro U hu
  obtain ⟨hu₁,hu₂⟩ := epg_mem.mp hu
  obtain ⟨i,hi,h⟩ := epg_cross_exists hd hd' hu₁ (by omega)
  have hh := epg_cross_level hd hm hN h
  have hmem : i ∈ Ico (m-N) j := mem_Ico.mpr ⟨hh,mem_range.mp hi⟩
  apply le_trans _ (single_le_sum (f:=fun a => epgMark w D d a U)
    (fun a _ => epg_mark_nonneg hw _ _ _) hmem)
  simp [epgMark,h]

end EPGGlobal
