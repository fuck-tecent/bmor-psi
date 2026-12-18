import Conjectures.ArxivProblems.FactorialSeparation.Part04

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1111 : thetaFold 0 1111 19 = 3888 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1130 : thetaBlock 0 0 1130 = 203450 :=
  thetaBlock_increment prefix0_1111 ((thetaFold_eq 0 1111 19).symm.trans thetaStep0_1111) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1129 : (∑ i ∈ Nat.primesLE 1129, approxBitsLo i) = 203450 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1129).trans prefix0_1130
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1130 : thetaFold 0 1130 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1133 : thetaBlock 0 0 1133 = 203450 :=
  thetaBlock_increment prefix0_1130 ((thetaFold_eq 0 1130 3).symm.trans thetaStep0_1130) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1132 : (∑ i ∈ Nat.primesLE 1132, approxBitsLo i) = 203450 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1132).trans prefix0_1133
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1133 : thetaFold 0 1133 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1138 : thetaBlock 0 0 1138 = 203450 :=
  thetaBlock_increment prefix0_1133 ((thetaFold_eq 0 1133 5).symm.trans thetaStep0_1133) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1137 : (∑ i ∈ Nat.primesLE 1137, approxBitsLo i) = 203450 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1137).trans prefix0_1138
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1138 : thetaFold 0 1138 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1142 : thetaBlock 0 0 1142 = 203450 :=
  thetaBlock_increment prefix0_1138 ((thetaFold_eq 0 1138 4).symm.trans thetaStep0_1138) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1141 : (∑ i ∈ Nat.primesLE 1141, approxBitsLo i) = 203450 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1141).trans prefix0_1142
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1142 : thetaFold 0 1142 8 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1150 : thetaBlock 0 0 1150 = 203450 :=
  thetaBlock_increment prefix0_1142 ((thetaFold_eq 0 1142 8).symm.trans thetaStep0_1142) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1149 : (∑ i ∈ Nat.primesLE 1149, approxBitsLo i) = 203450 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1149).trans prefix0_1150
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1150 : thetaFold 0 1150 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1151 : thetaBlock 0 0 1151 = 203450 :=
  thetaBlock_increment prefix0_1150 ((thetaFold_eq 0 1150 1).symm.trans thetaStep0_1150) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1150 : (∑ i ∈ Nat.primesLE 1150, approxBitsLo i) = 203450 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1150).trans prefix0_1151
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1151 : thetaFold 0 1151 8 = 2601 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1159 : thetaBlock 0 0 1159 = 206051 :=
  thetaBlock_increment prefix0_1151 ((thetaFold_eq 0 1151 8).symm.trans thetaStep0_1151) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1158 : (∑ i ∈ Nat.primesLE 1158, approxBitsLo i) = 206051 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1158).trans prefix0_1159
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1159 : thetaFold 0 1159 8 = 1303 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1167 : thetaBlock 0 0 1167 = 207354 :=
  thetaBlock_increment prefix0_1159 ((thetaFold_eq 0 1159 8).symm.trans thetaStep0_1159) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1166 : (∑ i ∈ Nat.primesLE 1166, approxBitsLo i) = 207354 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1166).trans prefix0_1167
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1167 : thetaFold 0 1167 7 = 1304 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1174 : thetaBlock 0 0 1174 = 208658 :=
  thetaBlock_increment prefix0_1167 ((thetaFold_eq 0 1167 7).symm.trans thetaStep0_1167) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1173 : (∑ i ∈ Nat.primesLE 1173, approxBitsLo i) = 208658 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1173).trans prefix0_1174
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1174 : thetaFold 0 1174 13 = 1305 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1187 : thetaBlock 0 0 1187 = 209963 :=
  thetaBlock_increment prefix0_1174 ((thetaFold_eq 0 1174 13).symm.trans thetaStep0_1174) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1186 : (∑ i ∈ Nat.primesLE 1186, approxBitsLo i) = 209963 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1186).trans prefix0_1187
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1187 : thetaFold 0 1187 3 = 1306 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1190 : thetaBlock 0 0 1190 = 211269 :=
  thetaBlock_increment prefix0_1187 ((thetaFold_eq 0 1187 3).symm.trans thetaStep0_1187) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1189 : (∑ i ∈ Nat.primesLE 1189, approxBitsLo i) = 211269 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1189).trans prefix0_1190
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1190 : thetaFold 0 1190 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1191 : thetaBlock 0 0 1191 = 211269 :=
  thetaBlock_increment prefix0_1190 ((thetaFold_eq 0 1190 1).symm.trans thetaStep0_1190) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1190 : (∑ i ∈ Nat.primesLE 1190, approxBitsLo i) = 211269 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1190).trans prefix0_1191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1191 : thetaFold 0 1191 4 = 1308 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1195 : thetaBlock 0 0 1195 = 212577 :=
  thetaBlock_increment prefix0_1191 ((thetaFold_eq 0 1191 4).symm.trans thetaStep0_1191) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1194 : (∑ i ∈ Nat.primesLE 1194, approxBitsLo i) = 212577 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1194).trans prefix0_1195
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1195 : thetaFold 0 1195 6 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1201 : thetaBlock 0 0 1201 = 212577 :=
  thetaBlock_increment prefix0_1195 ((thetaFold_eq 0 1195 6).symm.trans thetaStep0_1195) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1200 : (∑ i ∈ Nat.primesLE 1200, approxBitsLo i) = 212577 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1200).trans prefix0_1201
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1201 : thetaFold 0 1201 2 = 1309 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1203 : thetaBlock 0 0 1203 = 213886 :=
  thetaBlock_increment prefix0_1201 ((thetaFold_eq 0 1201 2).symm.trans thetaStep0_1201) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1202 : (∑ i ∈ Nat.primesLE 1202, approxBitsLo i) = 213886 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1202).trans prefix0_1203
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1203 : thetaFold 0 1203 13 = 1310 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1216 : thetaBlock 0 0 1216 = 215196 :=
  thetaBlock_increment prefix0_1203 ((thetaFold_eq 0 1203 13).symm.trans thetaStep0_1203) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1215 : (∑ i ∈ Nat.primesLE 1215, approxBitsLo i) = 215196 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1215).trans prefix0_1216
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1216 : thetaFold 0 1216 5 = 1311 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1221 : thetaBlock 0 0 1221 = 216507 :=
  thetaBlock_increment prefix0_1216 ((thetaFold_eq 0 1216 5).symm.trans thetaStep0_1216) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1220 : (∑ i ∈ Nat.primesLE 1220, approxBitsLo i) = 216507 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1220).trans prefix0_1221
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1221 : thetaFold 0 1221 9 = 2623 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1230 : thetaBlock 0 0 1230 = 219130 :=
  thetaBlock_increment prefix0_1221 ((thetaFold_eq 0 1221 9).symm.trans thetaStep0_1221) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1229 : (∑ i ∈ Nat.primesLE 1229, approxBitsLo i) = 219130 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1229).trans prefix0_1230
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1230 : thetaFold 0 1230 4 = 1312 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1234 : thetaBlock 0 0 1234 = 220442 :=
  thetaBlock_increment prefix0_1230 ((thetaFold_eq 0 1230 4).symm.trans thetaStep0_1230) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1233 : (∑ i ∈ Nat.primesLE 1233, approxBitsLo i) = 220442 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1233).trans prefix0_1234
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1234 : thetaFold 0 1234 13 = 1314 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1247 : thetaBlock 0 0 1247 = 221756 :=
  thetaBlock_increment prefix0_1234 ((thetaFold_eq 0 1234 13).symm.trans thetaStep0_1234) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1246 : (∑ i ∈ Nat.primesLE 1246, approxBitsLo i) = 221756 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1246).trans prefix0_1247
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1247 : thetaFold 0 1247 3 = 1316 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1250 : thetaBlock 0 0 1250 = 223072 :=
  thetaBlock_increment prefix0_1247 ((thetaFold_eq 0 1247 3).symm.trans thetaStep0_1247) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1249 : (∑ i ∈ Nat.primesLE 1249, approxBitsLo i) = 223072 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1249).trans prefix0_1250
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1250 : thetaFold 0 1250 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1251 : thetaBlock 0 0 1251 = 223072 :=
  thetaBlock_increment prefix0_1250 ((thetaFold_eq 0 1250 1).symm.trans thetaStep0_1250) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1250 : (∑ i ∈ Nat.primesLE 1250, approxBitsLo i) = 223072 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1250).trans prefix0_1251
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1251 : thetaFold 0 1251 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1258 : thetaBlock 0 0 1258 = 223072 :=
  thetaBlock_increment prefix0_1251 ((thetaFold_eq 0 1251 7).symm.trans thetaStep0_1251) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1257 : (∑ i ∈ Nat.primesLE 1257, approxBitsLo i) = 223072 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1257).trans prefix0_1258
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1258 : thetaFold 0 1258 2 = 1317 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1260 : thetaBlock 0 0 1260 = 224389 :=
  thetaBlock_increment prefix0_1258 ((thetaFold_eq 0 1258 2).symm.trans thetaStep0_1258) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1259 : (∑ i ∈ Nat.primesLE 1259, approxBitsLo i) = 224389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1259).trans prefix0_1260
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1260 : thetaFold 0 1260 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1261 : thetaBlock 0 0 1261 = 224389 :=
  thetaBlock_increment prefix0_1260 ((thetaFold_eq 0 1260 1).symm.trans thetaStep0_1260) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1260 : (∑ i ∈ Nat.primesLE 1260, approxBitsLo i) = 224389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1260).trans prefix0_1261
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1261 : thetaFold 0 1261 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1268 : thetaBlock 0 0 1268 = 224389 :=
  thetaBlock_increment prefix0_1261 ((thetaFold_eq 0 1261 7).symm.trans thetaStep0_1261) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1267 : (∑ i ∈ Nat.primesLE 1267, approxBitsLo i) = 224389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1267).trans prefix0_1268
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1268 : thetaFold 0 1268 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1270 : thetaBlock 0 0 1270 = 224389 :=
  thetaBlock_increment prefix0_1268 ((thetaFold_eq 0 1268 2).symm.trans thetaStep0_1268) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1269 : (∑ i ∈ Nat.primesLE 1269, approxBitsLo i) = 224389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1269).trans prefix0_1270
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1270 : thetaFold 0 1270 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1272 : thetaBlock 0 0 1272 = 224389 :=
  thetaBlock_increment prefix0_1270 ((thetaFold_eq 0 1270 2).symm.trans thetaStep0_1270) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1271 : (∑ i ∈ Nat.primesLE 1271, approxBitsLo i) = 224389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1271).trans prefix0_1272
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1272 : thetaFold 0 1272 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1277 : thetaBlock 0 0 1277 = 224389 :=
  thetaBlock_increment prefix0_1272 ((thetaFold_eq 0 1272 5).symm.trans thetaStep0_1272) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1276 : (∑ i ∈ Nat.primesLE 1276, approxBitsLo i) = 224389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1276).trans prefix0_1277
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1277 : thetaFold 0 1277 5 = 2640 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1282 : thetaBlock 0 0 1282 = 227029 :=
  thetaBlock_increment prefix0_1277 ((thetaFold_eq 0 1277 5).symm.trans thetaStep0_1277) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1281 : (∑ i ∈ Nat.primesLE 1281, approxBitsLo i) = 227029 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1281).trans prefix0_1282
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1282 : thetaFold 0 1282 3 = 1321 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1285 : thetaBlock 0 0 1285 = 228350 :=
  thetaBlock_increment prefix0_1282 ((thetaFold_eq 0 1282 3).symm.trans thetaStep0_1282) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1284 : (∑ i ∈ Nat.primesLE 1284, approxBitsLo i) = 228350 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1284).trans prefix0_1285
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1285 : thetaFold 0 1285 6 = 1322 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1291 : thetaBlock 0 0 1291 = 229672 :=
  thetaBlock_increment prefix0_1285 ((thetaFold_eq 0 1285 6).symm.trans thetaStep0_1285) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1290 : (∑ i ∈ Nat.primesLE 1290, approxBitsLo i) = 229672 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1290).trans prefix0_1291
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1291 : thetaFold 0 1291 5 = 1322 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1296 : thetaBlock 0 0 1296 = 230994 :=
  thetaBlock_increment prefix0_1291 ((thetaFold_eq 0 1291 5).symm.trans thetaStep0_1291) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1295 : (∑ i ∈ Nat.primesLE 1295, approxBitsLo i) = 230994 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1295).trans prefix0_1296
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1296 : thetaFold 0 1296 19 = 5293 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1315 : thetaBlock 0 0 1315 = 236287 :=
  thetaBlock_increment prefix0_1296 ((thetaFold_eq 0 1296 19).symm.trans thetaStep0_1296) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1314 : (∑ i ∈ Nat.primesLE 1314, approxBitsLo i) = 236287 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1314).trans prefix0_1315
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1315 : thetaFold 0 1315 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1318 : thetaBlock 0 0 1318 = 236287 :=
  thetaBlock_increment prefix0_1315 ((thetaFold_eq 0 1315 3).symm.trans thetaStep0_1315) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1317 : (∑ i ∈ Nat.primesLE 1317, approxBitsLo i) = 236287 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1317).trans prefix0_1318
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1318 : thetaFold 0 1318 12 = 3977 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1330 : thetaBlock 0 0 1330 = 240264 :=
  thetaBlock_increment prefix0_1318 ((thetaFold_eq 0 1318 12).symm.trans thetaStep0_1318) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1329 : (∑ i ∈ Nat.primesLE 1329, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1329).trans prefix0_1330
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1330 : thetaFold 0 1330 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1335 : thetaBlock 0 0 1335 = 240264 :=
  thetaBlock_increment prefix0_1330 ((thetaFold_eq 0 1330 5).symm.trans thetaStep0_1330) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1334 : (∑ i ∈ Nat.primesLE 1334, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1334).trans prefix0_1335
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1335 : thetaFold 0 1335 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1338 : thetaBlock 0 0 1338 = 240264 :=
  thetaBlock_increment prefix0_1335 ((thetaFold_eq 0 1335 3).symm.trans thetaStep0_1335) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1337 : (∑ i ∈ Nat.primesLE 1337, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1337).trans prefix0_1338
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1338 : thetaFold 0 1338 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1345 : thetaBlock 0 0 1345 = 240264 :=
  thetaBlock_increment prefix0_1338 ((thetaFold_eq 0 1338 7).symm.trans thetaStep0_1338) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1344 : (∑ i ∈ Nat.primesLE 1344, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1344).trans prefix0_1345
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1345 : thetaFold 0 1345 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1352 : thetaBlock 0 0 1352 = 240264 :=
  thetaBlock_increment prefix0_1345 ((thetaFold_eq 0 1345 7).symm.trans thetaStep0_1345) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1351 : (∑ i ∈ Nat.primesLE 1351, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1351).trans prefix0_1352
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1352 : thetaFold 0 1352 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1356 : thetaBlock 0 0 1356 = 240264 :=
  thetaBlock_increment prefix0_1352 ((thetaFold_eq 0 1352 4).symm.trans thetaStep0_1352) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1355 : (∑ i ∈ Nat.primesLE 1355, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1355).trans prefix0_1356
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1356 : thetaFold 0 1356 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1359 : thetaBlock 0 0 1359 = 240264 :=
  thetaBlock_increment prefix0_1356 ((thetaFold_eq 0 1356 3).symm.trans thetaStep0_1356) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1358 : (∑ i ∈ Nat.primesLE 1358, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1358).trans prefix0_1359
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1359 : thetaFold 0 1359 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1361 : thetaBlock 0 0 1361 = 240264 :=
  thetaBlock_increment prefix0_1359 ((thetaFold_eq 0 1359 2).symm.trans thetaStep0_1359) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1360 : (∑ i ∈ Nat.primesLE 1360, approxBitsLo i) = 240264 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1360).trans prefix0_1361
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1361 : thetaFold 0 1361 8 = 2664 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1369 : thetaBlock 0 0 1369 = 242928 :=
  thetaBlock_increment prefix0_1361 ((thetaFold_eq 0 1361 8).symm.trans thetaStep0_1361) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1368 : (∑ i ∈ Nat.primesLE 1368, approxBitsLo i) = 242928 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1368).trans prefix0_1369
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1369 : thetaFold 0 1369 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1371 : thetaBlock 0 0 1371 = 242928 :=
  thetaBlock_increment prefix0_1369 ((thetaFold_eq 0 1369 2).symm.trans thetaStep0_1369) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1370 : (∑ i ∈ Nat.primesLE 1370, approxBitsLo i) = 242928 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1370).trans prefix0_1371
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1371 : thetaFold 0 1371 6 = 1333 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1377 : thetaBlock 0 0 1377 = 244261 :=
  thetaBlock_increment prefix0_1371 ((thetaFold_eq 0 1371 6).symm.trans thetaStep0_1371) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1376 : (∑ i ∈ Nat.primesLE 1376, approxBitsLo i) = 244261 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1376).trans prefix0_1377
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1377 : thetaFold 0 1377 12 = 1334 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1389 : thetaBlock 0 0 1389 = 245595 :=
  thetaBlock_increment prefix0_1377 ((thetaFold_eq 0 1377 12).symm.trans thetaStep0_1377) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1388 : (∑ i ∈ Nat.primesLE 1388, approxBitsLo i) = 245595 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1388).trans prefix0_1389
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1389 : thetaFold 0 1389 12 = 1336 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1401 : thetaBlock 0 0 1401 = 246931 :=
  thetaBlock_increment prefix0_1389 ((thetaFold_eq 0 1389 12).symm.trans thetaStep0_1389) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1400 : (∑ i ∈ Nat.primesLE 1400, approxBitsLo i) = 246931 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1400).trans prefix0_1401
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1401 : thetaFold 0 1401 8 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1409 : thetaBlock 0 0 1409 = 246931 :=
  thetaBlock_increment prefix0_1401 ((thetaFold_eq 0 1401 8).symm.trans thetaStep0_1401) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1408 : (∑ i ∈ Nat.primesLE 1408, approxBitsLo i) = 246931 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1408).trans prefix0_1409
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1409 : thetaFold 0 1409 2 = 1338 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1411 : thetaBlock 0 0 1411 = 248269 :=
  thetaBlock_increment prefix0_1409 ((thetaFold_eq 0 1409 2).symm.trans thetaStep0_1409) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1410 : (∑ i ∈ Nat.primesLE 1410, approxBitsLo i) = 248269 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1410).trans prefix0_1411
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1411 : thetaFold 0 1411 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1416 : thetaBlock 0 0 1416 = 248269 :=
  thetaBlock_increment prefix0_1411 ((thetaFold_eq 0 1411 5).symm.trans thetaStep0_1411) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1415 : (∑ i ∈ Nat.primesLE 1415, approxBitsLo i) = 248269 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1415).trans prefix0_1416
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1416 : thetaFold 0 1416 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1419 : thetaBlock 0 0 1419 = 248269 :=
  thetaBlock_increment prefix0_1416 ((thetaFold_eq 0 1416 3).symm.trans thetaStep0_1416) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1418 : (∑ i ∈ Nat.primesLE 1418, approxBitsLo i) = 248269 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1418).trans prefix0_1419
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1419 : thetaFold 0 1419 6 = 1339 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1425 : thetaBlock 0 0 1425 = 249608 :=
  thetaBlock_increment prefix0_1419 ((thetaFold_eq 0 1419 6).symm.trans thetaStep0_1419) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1424 : (∑ i ∈ Nat.primesLE 1424, approxBitsLo i) = 249608 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1424).trans prefix0_1425
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1425 : thetaFold 0 1425 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1426 : thetaBlock 0 0 1426 = 249608 :=
  thetaBlock_increment prefix0_1425 ((thetaFold_eq 0 1425 1).symm.trans thetaStep0_1425) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1425 : (∑ i ∈ Nat.primesLE 1425, approxBitsLo i) = 249608 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1425).trans prefix0_1426
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1426 : thetaFold 0 1426 9 = 4021 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1435 : thetaBlock 0 0 1435 = 253629 :=
  thetaBlock_increment prefix0_1426 ((thetaFold_eq 0 1426 9).symm.trans thetaStep0_1426) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1434 : (∑ i ∈ Nat.primesLE 1434, approxBitsLo i) = 253629 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1434).trans prefix0_1435
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1435 : thetaFold 0 1435 8 = 1341 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1443 : thetaBlock 0 0 1443 = 254970 :=
  thetaBlock_increment prefix0_1435 ((thetaFold_eq 0 1435 8).symm.trans thetaStep0_1435) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1442 : (∑ i ∈ Nat.primesLE 1442, approxBitsLo i) = 254970 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1442).trans prefix0_1443
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1443 : thetaFold 0 1443 12 = 4028 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1455 : thetaBlock 0 0 1455 = 258998 :=
  thetaBlock_increment prefix0_1443 ((thetaFold_eq 0 1443 12).symm.trans thetaStep0_1443) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1454 : (∑ i ∈ Nat.primesLE 1454, approxBitsLo i) = 258998 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1454).trans prefix0_1455
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1455 : thetaFold 0 1455 10 = 1344 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1465 : thetaBlock 0 0 1465 = 260342 :=
  thetaBlock_increment prefix0_1455 ((thetaFold_eq 0 1455 10).symm.trans thetaStep0_1455) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1464 : (∑ i ∈ Nat.primesLE 1464, approxBitsLo i) = 260342 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1464).trans prefix0_1465
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1465 : thetaFold 0 1465 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1468 : thetaBlock 0 0 1468 = 260342 :=
  thetaBlock_increment prefix0_1465 ((thetaFold_eq 0 1465 3).symm.trans thetaStep0_1465) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1467 : (∑ i ∈ Nat.primesLE 1467, approxBitsLo i) = 260342 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1467).trans prefix0_1468
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1468 : thetaFold 0 1468 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1471 : thetaBlock 0 0 1471 = 260342 :=
  thetaBlock_increment prefix0_1468 ((thetaFold_eq 0 1468 3).symm.trans thetaStep0_1468) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1470 : (∑ i ∈ Nat.primesLE 1470, approxBitsLo i) = 260342 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1470).trans prefix0_1471
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1471 : thetaFold 0 1471 4 = 1346 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1475 : thetaBlock 0 0 1475 = 261688 :=
  thetaBlock_increment prefix0_1471 ((thetaFold_eq 0 1471 4).symm.trans thetaStep0_1471) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1474 : (∑ i ∈ Nat.primesLE 1474, approxBitsLo i) = 261688 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1474).trans prefix0_1475
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1475 : thetaFold 0 1475 7 = 1348 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1482 : thetaBlock 0 0 1482 = 263036 :=
  thetaBlock_increment prefix0_1475 ((thetaFold_eq 0 1475 7).symm.trans thetaStep0_1475) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1481 : (∑ i ∈ Nat.primesLE 1481, approxBitsLo i) = 263036 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1481).trans prefix0_1482
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1482 : thetaFold 0 1482 15 = 5394 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1497 : thetaBlock 0 0 1497 = 268430 :=
  thetaBlock_increment prefix0_1482 ((thetaFold_eq 0 1482 15).symm.trans thetaStep0_1482) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1496 : (∑ i ∈ Nat.primesLE 1496, approxBitsLo i) = 268430 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1496).trans prefix0_1497
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1497 : thetaFold 0 1497 3 = 1350 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1500 : thetaBlock 0 0 1500 = 269780 :=
  thetaBlock_increment prefix0_1497 ((thetaFold_eq 0 1497 3).symm.trans thetaStep0_1497) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1499 : (∑ i ∈ Nat.primesLE 1499, approxBitsLo i) = 269780 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1499).trans prefix0_1500
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1500 : thetaFold 0 1500 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1501 : thetaBlock 0 0 1501 = 269780 :=
  thetaBlock_increment prefix0_1500 ((thetaFold_eq 0 1500 1).symm.trans thetaStep0_1500) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1500 : (∑ i ∈ Nat.primesLE 1500, approxBitsLo i) = 269780 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1500).trans prefix0_1501
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1501 : thetaFold 0 1501 19 = 1350 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1520 : thetaBlock 0 0 1520 = 271130 :=
  thetaBlock_increment prefix0_1501 ((thetaFold_eq 0 1501 19).symm.trans thetaStep0_1501) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1519 : (∑ i ∈ Nat.primesLE 1519, approxBitsLo i) = 271130 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1519).trans prefix0_1520
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1520 : thetaFold 0 1520 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1521 : thetaBlock 0 0 1521 = 271130 :=
  thetaBlock_increment prefix0_1520 ((thetaFold_eq 0 1520 1).symm.trans thetaStep0_1520) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1520 : (∑ i ∈ Nat.primesLE 1520, approxBitsLo i) = 271130 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1520).trans prefix0_1521
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1521 : thetaFold 0 1521 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1522 : thetaBlock 0 0 1522 = 271130 :=
  thetaBlock_increment prefix0_1521 ((thetaFold_eq 0 1521 1).symm.trans thetaStep0_1521) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1521 : (∑ i ∈ Nat.primesLE 1521, approxBitsLo i) = 271130 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1521).trans prefix0_1522
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1522 : thetaFold 0 1522 12 = 2705 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1534 : thetaBlock 0 0 1534 = 273835 :=
  thetaBlock_increment prefix0_1522 ((thetaFold_eq 0 1522 12).symm.trans thetaStep0_1522) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1533 : (∑ i ∈ Nat.primesLE 1533, approxBitsLo i) = 273835 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1533).trans prefix0_1534
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1534 : thetaFold 0 1534 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1535 : thetaBlock 0 0 1535 = 273835 :=
  thetaBlock_increment prefix0_1534 ((thetaFold_eq 0 1534 1).symm.trans thetaStep0_1534) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1534 : (∑ i ∈ Nat.primesLE 1534, approxBitsLo i) = 273835 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1534).trans prefix0_1535
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1535 : thetaFold 0 1535 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1537 : thetaBlock 0 0 1537 = 273835 :=
  thetaBlock_increment prefix0_1535 ((thetaFold_eq 0 1535 2).symm.trans thetaStep0_1535) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1536 : (∑ i ∈ Nat.primesLE 1536, approxBitsLo i) = 273835 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1536).trans prefix0_1537
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1537 : thetaFold 0 1537 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1538 : thetaBlock 0 0 1538 = 273835 :=
  thetaBlock_increment prefix0_1537 ((thetaFold_eq 0 1537 1).symm.trans thetaStep0_1537) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1537 : (∑ i ∈ Nat.primesLE 1537, approxBitsLo i) = 273835 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1537).trans prefix0_1538
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1538 : thetaFold 0 1538 11 = 1354 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1549 : thetaBlock 0 0 1549 = 275189 :=
  thetaBlock_increment prefix0_1538 ((thetaFold_eq 0 1538 11).symm.trans thetaStep0_1538) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1548 : (∑ i ∈ Nat.primesLE 1548, approxBitsLo i) = 275189 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1548).trans prefix0_1549
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1549 : thetaFold 0 1549 6 = 2711 := by decide +kernel
end FactorialSeparation
