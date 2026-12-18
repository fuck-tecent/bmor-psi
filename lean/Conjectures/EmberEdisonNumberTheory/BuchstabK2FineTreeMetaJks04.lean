import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks04.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaJks04

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks04 :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let d213 := BuchstabSwitchingK2.FiniteSlabs.d213
let d261 := BuchstabSwitchingK2.FiniteSlabs.d261
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.JksSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(32,29,d5),(32,30,d5),(32,31,d1),(32,31,d5),(33,0,d0),(33,1,d1),(33,2,d5),(33,3,d4),(33,4,d4),(33,4,d261),(33,5,d4),(33,5,d261),
      (33,6,d4),(33,7,d4),(33,8,d213),(33,9,d213),(33,10,d5),(33,10,d213),(33,11,d5),(33,11,d213),(33,12,d5),(33,12,d213),(33,13,d5),(33,13,d213),
      (33,14,d5),(33,14,d213),(33,15,d5),(33,15,d213),(33,16,d5),(33,16,d213),(33,17,d5),(33,17,d213),(33,18,d5),(33,18,d213),(33,19,d5),(33,19,d213),
      (33,20,d5),(33,20,d213),(33,21,d5),(33,22,d5),(33,23,d5),(33,24,d5),(33,25,d5),(33,26,d5),(33,27,d5),(33,28,d5),(33,29,d5),(33,30,d5),
      (33,31,d5),(33,32,d5),(34,0,d0),(34,1,d1),(34,2,d5),(34,3,d4),(34,4,d4),(34,4,d261),(34,5,d4),(34,5,d261),(34,6,d4),(34,7,d4),
      (34,8,d213),(34,9,d213),(34,10,d5),(34,10,d213),(34,11,d5),(34,11,d213),(34,12,d5),(34,12,d213),(34,13,d5),(34,13,d213),(34,14,d5),(34,14,d213),
      (34,15,d5),(34,15,d213),(34,16,d5),(34,16,d213),(34,17,d5),(34,17,d213),(34,18,d5),(34,18,d213),(34,19,d5),(34,19,d213),(34,20,d5),(34,20,d213),
      (34,21,d5),(34,22,d5),(34,23,d5),(34,24,d5),(34,25,d5),(34,26,d5),(34,27,d5),(34,28,d5),(34,29,d5),(34,30,d5),(34,31,d5),(34,32,d5),
      (34,33,d5),(35,0,d0),(35,1,d1),(35,2,d5),(35,3,d4),(35,4,d4),(35,4,d261),(35,5,d4),(35,5,d261),(35,6,d4),(35,7,d4),(35,8,d213),
      (35,9,d213),(35,10,d213),(35,11,d5),(35,11,d213),(35,12,d5),(35,12,d213),(35,13,d5),(35,13,d213),(35,14,d5),(35,14,d213),(35,15,d5),(35,15,d213),
      (35,16,d5),(35,16,d213),(35,17,d5),(35,17,d213),(35,18,d5),(35,18,d213),(35,19,d5),(35,19,d213),(35,20,d5),(35,21,d5),(35,22,d5),(35,23,d5),
      (35,24,d5),(35,25,d5),(35,26,d5),(35,27,d5),(35,28,d5),(35,29,d5),(35,30,d5),(35,31,d5),(35,32,d5),(35,33,d5),(35,34,d5),(36,0,d0),
      (36,1,d1),(36,2,d5),(36,3,d4),(36,4,d261),(36,5,d4),(36,6,d4),(36,7,d4),(36,8,d213),(36,9,d213),(36,10,d213),(36,11,d213),(36,12,d5),
      (36,12,d213),(36,13,d5),(36,13,d213),(36,14,d5),(36,14,d213),(36,15,d5),(36,15,d213),(36,16,d5),(36,16,d213),(36,17,d5),(36,17,d213),(36,18,d5),
      (36,18,d213),(36,19,d5),(36,19,d213),(36,20,d5),(36,21,d5),(36,22,d5),(36,23,d5),(36,24,d5),(36,25,d5),(36,26,d5),(36,27,d5),(36,28,d5),
      (36,29,d5),(36,30,d5),(36,31,d5),(36,32,d5),(36,33,d5),(36,34,d5),(36,35,d5),(37,0,d0),(37,1,d1),(37,2,d5),(37,3,d4),(37,4,d261),
      (37,5,d4),(37,6,d4),(37,7,d4),(37,8,d213),(37,9,d213),(37,10,d213),(37,11,d213),(37,12,d213),(37,13,d5),(37,13,d213),(37,14,d5),(37,14,d213),
      (37,15,d5),(37,15,d213),(37,16,d5),(37,16,d213),(37,17,d5),(37,17,d213),(37,18,d5),(37,18,d213),(37,19,d5),(37,20,d5),(37,21,d5),(37,22,d5),
      (37,23,d5),(37,24,d5),(37,25,d5),(37,26,d5),(37,27,d5),(37,28,d5),(37,29,d5),(37,30,d5),(37,31,d5),(37,32,d5),(37,33,d5),(37,34,d5),
      (37,35,d5),(37,36,d5),(38,0,d0),(38,1,d1),(38,2,d5),(38,3,d4),(38,4,d261),(38,5,d4),(38,6,d4),(38,7,d4),(38,8,d213),(38,9,d213),
      (38,10,d213),(38,11,d213),(38,12,d213),(38,13,d5),(38,13,d213),(38,14,d5),(38,14,d213),(38,15,d5),(38,15,d213),(38,16,d5),(38,16,d213),(38,17,d5),
      (38,17,d213),(38,18,d5),(38,19,d5),(38,20,d5),(38,21,d5),(38,22,d5),(38,23,d5),(38,24,d5),(38,25,d5),(38,26,d5),(38,27,d5),(38,28,d5),
      (38,29,d5),(38,30,d5),(38,31,d5),(38,32,d5),(38,33,d5),(38,34,d5),(38,35,d5),(38,36,d5),(38,37,d5),(39,0,d0),(39,1,d1),(39,2,d5),
      (39,3,d4),(39,4,d261),(39,5,d4),(39,6,d4),(39,7,d4),(39,8,d213),(39,9,d213),(39,10,d213),(39,11,d213),(39,12,d213),(39,13,d213),(39,14,d5),
      (39,14,d213),(39,15,d5),(39,15,d213),(39,16,d5),(39,16,d213),(39,17,d5),(39,18,d5),(39,19,d5),(39,20,d5),(39,21,d5),(39,22,d5),(39,23,d5),
      (39,24,d5),(39,25,d5),(39,26,d5),(39,27,d5),(39,28,d5),(39,29,d5),(39,30,d5),(39,31,d5),(39,32,d5),(39,33,d5),(39,34,d5),(39,35,d5),
      (39,36,d5),(39,37,d1),(39,38,d1),(40,0,d0),(40,1,d1),(40,2,d5),(40,3,d4),(40,4,d261),(40,5,d4),(40,6,d4),(40,7,d4),(40,8,d213),
      (40,9,d213),(40,10,d213),(40,11,d213),(40,12,d213),(40,13,d213),(40,14,d213),(40,15,d5),(40,15,d213),(40,16,d5),(40,16,d213),(40,17,d5),(40,18,d5),
      (40,19,d5),(40,20,d5),(40,21,d5),(40,22,d5),(40,23,d5),(40,24,d5),(40,25,d5),(40,26,d5),(40,27,d5),(40,28,d5),(40,29,d5),(40,30,d5),
      (40,31,d5),(40,32,d5),(40,33,d5),(40,34,d5),(40,35,d5),(40,36,d1),(40,37,d1),(40,38,d1),(40,39,d1),(41,0,d0),(41,1,d1),(41,2,d5),
      (41,3,d4),(41,4,d261),(41,5,d4),(41,6,d4),(41,7,d213),(41,8,d213),(41,9,d213),(41,10,d213),(41,11,d213),(41,12,d213),(41,13,d213),(41,14,d213),
      (41,15,d5),(41,15,d213),(41,16,d5),(41,16,d213),(41,17,d5),(41,18,d5),(41,19,d5),(41,20,d5),(41,21,d5),(41,22,d5),(41,23,d5),(41,24,d5),
      (41,25,d5),(41,26,d5),(41,27,d5),(41,28,d5),(41,29,d5),(41,30,d5),(41,31,d5),(41,32,d5),(41,33,d5),(41,34,d5),(41,35,d1),(41,36,d1),
      (41,37,d1),(41,38,d1),(41,39,d1),(41,40,d1)] : List (Nat × Nat × BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2.1 x.2.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1209⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1210⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1211⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1212⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1213⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1214⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1215⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1216⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1217⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1218⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1219⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1220⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1221⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1222⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1223⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1224⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1225⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1226⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1227⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1228⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1229⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1230⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1231⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1232⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1233⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1234⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1235⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1236⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1237⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1238⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1239⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1240⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1241⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1242⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1243⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1244⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1245⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1246⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1247⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1248⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1249⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1250⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1251⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1252⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1253⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1254⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1255⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1256⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1257⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1258⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1259⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1260⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1261⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1262⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1263⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1264⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1265⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1266⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1267⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1268⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1269⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1270⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1271⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1272⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1273⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1274⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1275⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1276⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1277⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1278⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1279⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1280⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1281⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1282⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1283⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1284⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1285⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1286⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1287⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1288⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1289⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1290⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1291⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1292⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1293⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1294⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1295⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1296⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1297⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1298⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1299⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1300⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1301⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1302⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1303⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1304⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1305⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1306⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1307⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1308⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1309⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1310⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1311⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1312⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1313⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1314⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1315⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1316⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1317⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1318⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1319⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1320⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1321⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1322⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1323⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1324⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1325⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1326⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1327⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1328⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1329⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1330⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1331⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1332⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1333⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1334⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1335⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1336⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1337⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1338⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1339⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1340⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1341⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1342⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1343⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1344⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1345⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1346⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1347⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1348⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1349⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1350⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1351⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1352⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1353⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1354⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1355⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1356⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1357⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1358⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1359⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1360⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1361⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1362⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1363⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1364⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1365⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1366⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1367⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1368⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1369⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1370⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1371⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1372⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1373⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1374⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1375⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1376⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1377⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1378⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1379⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1380⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1381⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1382⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1383⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1384⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1385⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1386⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1387⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1388⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1389⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1390⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1391⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1392⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1393⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1394⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1395⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1396⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1397⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1398⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1399⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1400⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1401⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1402⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1403⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1404⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1405⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1406⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1407⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1408⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1409⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1410⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1411⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1412⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1413⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1414⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1415⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1416⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1417⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1418⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1419⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1420⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1421⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1422⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1423⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1424⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1425⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1426⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1427⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1428⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1429⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1430⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1431⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1432⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1433⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1434⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1435⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1436⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1437⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1438⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1439⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1440⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1441⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1442⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1443⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1444⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1445⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1446⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1447⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1448⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1449⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1450⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1451⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1452⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1453⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1454⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1455⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1456⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1457⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1458⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1459⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1460⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1461⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1462⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1463⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1464⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1465⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1466⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1467⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1468⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1469⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1470⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1471⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1472⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1473⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1474⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1475⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1476⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1477⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1478⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1479⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1480⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1481⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1482⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1483⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1484⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1485⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1486⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1487⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1488⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1489⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1490⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1491⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1492⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1493⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1494⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1495⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1496⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1497⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1498⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1499⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1500⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1501⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1502⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1503⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1504⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1505⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1506⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1507⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1508⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1509⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1510⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1511⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1512⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1513⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1514⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1515⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1516⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1517⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1518⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1519⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1520⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1521⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1522⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1523⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1524⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1525⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1526⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1527⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1528⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1529⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1530⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1531⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1532⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1533⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1534⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1535⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1536⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1537⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1538⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1539⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1540⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1541⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1542⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1543⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1544⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1545⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1546⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1547⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1548⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1549⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1550⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1551⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1552⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1553⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1554⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1555⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1556⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1557⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1558⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1559⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1560⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1561⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1562⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1563⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1564⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1565⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1566⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1567⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1568⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1569⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1570⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1571⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1572⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1573⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1574⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1575⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1576⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1577⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1578⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1579⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1580⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1581⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1582⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1583⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1584⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1585⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1586⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1587⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1588⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1589⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1590⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1591⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1592⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1593⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1594⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1595⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1596⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1597⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1598⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1599⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1600⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1601⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1602⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1603⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1604⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1605⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1606⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1607⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1608⟩, ?_⟩
  exact fun _ h => nomatch h
