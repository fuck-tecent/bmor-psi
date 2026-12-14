import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms19P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored828 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 828))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node828 : Batch plan19 828 844 := .node 828 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 828) stored828 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored844 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 844))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node844 : Batch plan19 844 860 := .node 844 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 844) stored844 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored860 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 860))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node860 : Batch plan19 860 876 := .node 860 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 860) stored860 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored876 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 876))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node876 : Batch plan19 876 892 := .node 876 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 876) stored876 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored892 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 892))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node892 : Batch plan19 892 908 := .node 892 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 892) stored892 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored908 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 908))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node908 : Batch plan19 908 924 := .node 908 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 908) stored908 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored924 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 924))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node924 : Batch plan19 924 940 := .node 924 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 924) stored924 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored940 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 940))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node940 : Batch plan19 940 956 := .node 940 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 940) stored940 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored956 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 956))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node956 : Batch plan19 956 964 := .node 956 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 956) stored956 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored964 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 964))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node964 : Batch plan19 964 966 := .node 964 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 964) stored964 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan19 828 966 :=
  (Batch.join (Batch.join (Batch.join node828 node844) (Batch.join node860 (Batch.join node876 node892))) (Batch.join (Batch.join node908 node924) (Batch.join node940 (Batch.join node956 node964))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored966 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 966))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node966 : Batch plan19 966 982 := .node 966 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 966) stored966 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored982 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 982))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node982 : Batch plan19 982 998 := .node 982 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 982) stored982 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored998 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 998))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node998 : Batch plan19 998 1014 := .node 998 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 998) stored998 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1014 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1014))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1014 : Batch plan19 1014 1030 := .node 1014 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1014) stored1014 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1030 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1030))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1030 : Batch plan19 1030 1046 := .node 1030 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1030) stored1030 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1046 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1046))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1046 : Batch plan19 1046 1062 := .node 1046 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1046) stored1046 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1062 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1062))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1062 : Batch plan19 1062 1078 := .node 1062 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1062) stored1062 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1078 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1078))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1078 : Batch plan19 1078 1094 := .node 1078 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 1078) stored1078 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1094 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 1094))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1094 : Batch plan19 1094 1102 := .node 1094 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 1094) stored1094 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1102 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 1102))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1102 : Batch plan19 1102 1104 := .node 1102 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 1102) stored1102 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan19 966 1104 :=
  (Batch.join (Batch.join (Batch.join node966 node982) (Batch.join node998 (Batch.join node1014 node1030))) (Batch.join (Batch.join node1046 node1062) (Batch.join node1078 (Batch.join node1094 node1102))))
end Astra.P19
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1104 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1104))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1104 : Batch plan19 1104 1120 := .node 1104 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1104) stored1104 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1120 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1120))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1120 : Batch plan19 1120 1136 := .node 1120 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1120) stored1120 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1136 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1136))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1136 : Batch plan19 1136 1152 := .node 1136 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1136) stored1136 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1152 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1152))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1152 : Batch plan19 1152 1168 := .node 1152 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1152) stored1152 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1168 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1168))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1168 : Batch plan19 1168 1184 := .node 1168 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1168) stored1168 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1184 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1184))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1184 : Batch plan19 1184 1200 := .node 1184 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1184) stored1184 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1200 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1200))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1200 : Batch plan19 1200 1216 := .node 1200 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1200) stored1200 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1216 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1216))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1216 : Batch plan19 1216 1232 := .node 1216 4 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan19 4 1216) stored1216 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1232 := held (ensure (Archive.down8 589824 4) (Archive.up8 589824 4) (actual plan19 3 1232))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1232 : Batch plan19 1232 1240 := .node 1232 3 (liftChecked (Archive.down8 589824 4) (Archive.up8 589824 4) (actual plan19 3 1232) stored1232 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1240 := held (ensure (Archive.down8 147456 4) (Archive.up8 147456 4) (actual plan19 1 1240))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1240 : Batch plan19 1240 1242 := .node 1240 1 (liftChecked (Archive.down8 147456 4) (Archive.up8 147456 4) (actual plan19 1 1240) stored1240 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan19 1104 1242 :=
  (Batch.join (Batch.join (Batch.join node1104 node1120) (Batch.join node1136 (Batch.join node1152 node1168))) (Batch.join (Batch.join node1184 node1200) (Batch.join node1216 (Batch.join node1232 node1240))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1242 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1242))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1242 : Batch plan19 1242 1258 := .node 1242 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1242) stored1242 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1258 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1258))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1258 : Batch plan19 1258 1274 := .node 1258 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1258) stored1258 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1274 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1274))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1274 : Batch plan19 1274 1290 := .node 1274 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1274) stored1274 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1290 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1290))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1290 : Batch plan19 1290 1306 := .node 1290 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1290) stored1290 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1306 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1306))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1306 : Batch plan19 1306 1322 := .node 1306 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1306) stored1306 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1322 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1322))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1322 : Batch plan19 1322 1338 := .node 1322 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1322) stored1322 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1338 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1338))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1338 : Batch plan19 1338 1354 := .node 1338 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1338) stored1338 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1354 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1354))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1354 : Batch plan19 1354 1370 := .node 1354 4 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan19 4 1354) stored1354 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1370 := held (ensure (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan19 3 1370))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1370 : Batch plan19 1370 1378 := .node 1370 3 (liftChecked (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan19 3 1370) stored1370 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1378 := held (ensure (Archive.down8 147456 2) (Archive.up8 147456 2) (actual plan19 1 1378))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1378 : Batch plan19 1378 1380 := .node 1378 1 (liftChecked (Archive.down8 147456 2) (Archive.up8 147456 2) (actual plan19 1 1378) stored1378 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan19 1242 1380 :=
  (Batch.join (Batch.join (Batch.join node1242 node1258) (Batch.join node1274 (Batch.join node1290 node1306))) (Batch.join (Batch.join node1322 node1338) (Batch.join node1354 (Batch.join node1370 node1378))))
end Astra.P19
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1380 : Batch plan19 1380 1396 := .node 1380 4 (held (actual plan19 4 1380))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1396 : Batch plan19 1396 1412 := .node 1396 4 (held (actual plan19 4 1396))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1412 : Batch plan19 1412 1428 := .node 1412 4 (held (actual plan19 4 1412))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1428 : Batch plan19 1428 1444 := .node 1428 4 (held (actual plan19 4 1428))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1444 : Batch plan19 1444 1460 := .node 1444 4 (held (actual plan19 4 1444))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1460 : Batch plan19 1460 1476 := .node 1460 4 (held (actual plan19 4 1460))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1476 : Batch plan19 1476 1484 := .node 1476 3 (held (actual plan19 3 1476))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1484 : Batch plan19 1484 1492 := .node 1484 3 (held (actual plan19 3 1484))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1492 : Batch plan19 1492 1500 := .node 1492 3 (held (actual plan19 3 1492))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1500 : Batch plan19 1500 1508 := .node 1500 3 (held (actual plan19 3 1500))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1508 : Batch plan19 1508 1516 := .node 1508 3 (held (actual plan19 3 1508))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1516 : Batch plan19 1516 1518 := .node 1516 1 (held (actual plan19 1 1516))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan19 1380 1518 :=
  (Batch.join (Batch.join (Batch.join node1380 (Batch.join node1396 node1412)) (Batch.join node1428 (Batch.join node1444 node1460))) (Batch.join (Batch.join node1476 (Batch.join node1484 node1492)) (Batch.join node1500 (Batch.join node1508 node1516))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1518 : Batch plan19 1518 1526 := .node 1518 3 (held (actual plan19 3 1518))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1526 : Batch plan19 1526 1534 := .node 1526 3 (held (actual plan19 3 1526))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1534 : Batch plan19 1534 1538 := .node 1534 2 (held (actual plan19 2 1534))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1538 : Batch plan19 1538 1542 := .node 1538 2 (held (actual plan19 2 1538))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1542 : Batch plan19 1542 1546 := .node 1542 2 (held (actual plan19 2 1542))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1546 : Batch plan19 1546 1550 := .node 1546 2 (held (actual plan19 2 1546))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1550 : Batch plan19 1550 1554 := .node 1550 2 (held (actual plan19 2 1550))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1554 : Batch plan19 1554 1558 := .node 1554 2 (held (actual plan19 2 1554))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1558 : Batch plan19 1558 1562 := .node 1558 2 (held (actual plan19 2 1558))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1562 : Batch plan19 1562 1566 := .node 1562 2 (held (actual plan19 2 1562))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1566 : Batch plan19 1566 1570 := .node 1566 2 (held (actual plan19 2 1566))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1570 : Batch plan19 1570 1574 := .node 1570 2 (held (actual plan19 2 1570))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1574 : Batch plan19 1574 1578 := .node 1574 2 (held (actual plan19 2 1574))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1578 : Batch plan19 1578 1582 := .node 1578 2 (held (actual plan19 2 1578))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1582 : Batch plan19 1582 1598 := .node 1582 4 (held (actual plan19 4 1582))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1598 : Batch plan19 1598 1614 := .node 1598 4 (held (actual plan19 4 1598))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1614 : Batch plan19 1614 1630 := .node 1614 4 (held (actual plan19 4 1614))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1630 : Batch plan19 1630 1646 := .node 1630 4 (held (actual plan19 4 1630))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1646 : Batch plan19 1646 1654 := .node 1646 3 (held (actual plan19 3 1646))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1654 : Batch plan19 1654 1656 := .node 1654 1 (held (actual plan19 1 1654))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate11 : Batch plan19 1518 1656 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node1518 node1526) (Batch.join node1534 (Batch.join node1538 node1542))) (Batch.join (Batch.join node1546 node1550) (Batch.join node1554 (Batch.join node1558 node1562)))) (Batch.join (Batch.join (Batch.join node1566 node1570) (Batch.join node1574 (Batch.join node1578 node1582))) (Batch.join (Batch.join node1598 node1614) (Batch.join node1630 (Batch.join node1646 node1654)))))
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P19
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 138 0 plate0
  | 1 => panel 138 1 plate1
  | 2 => panel 138 2 plate2
  | 3 => panel 138 3 plate3
  | 4 => panel 138 4 plate4
  | 5 => panel 138 5 plate5
  | 6 => panel 138 6 plate6
  | 7 => panel 138 7 plate7
  | 8 => panel 138 8 plate8
  | 9 => panel 138 9 plate9
  | 10 => panel 138 10 plate10
  | 11 => panel 138 11 plate11
  | _ => fun _ => 0
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P19
def fee1 : Nat → Nat
  | 0 => 29
  | 1 => 103
  | 2 => 390
  | 3 => 1802
  | 4 => 8021
  | 5 => 35182
  | 6 => 154788
  | 7 => 681861
  | 8 => 3002792
  | 9 => 13222794
  | 10 => 58227752
  | 11 => 69758137
  | _ => 0
def key0 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 18 565248 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 18 565248 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 18 565248 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 18 565248 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 18 565248 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 18 565248 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 18 565248 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 18 565248 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨2,9,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 18 565248 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 18 565248 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 18 565248 (fee1 10) key10 (source 10 20))
def key11 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root11 := held (precode 18 565248 (fee1 11) key11 (source 11 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 18 565248 (root0.val-1)
  | 1,_ => key1.decode 18 565248 (root1.val-1)
  | 2,_ => key2.decode 18 565248 (root2.val-1)
  | 3,_ => key3.decode 18 565248 (root3.val-1)
  | 4,_ => key4.decode 18 565248 (root4.val-1)
  | 5,_ => key5.decode 18 565248 (root5.val-1)
  | 6,_ => key6.decode 18 565248 (root6.val-1)
  | 7,_ => key7.decode 18 565248 (root7.val-1)
  | 8,_ => key8.decode 18 565248 (root8.val-1)
  | 9,_ => key9.decode 18 565248 (root9.val-1)
  | 10,_ => key10.decode 18 565248 (root10.val-1)
  | 11,_ => key11.decode 18 565248 (root11.val-1)
  | _,_ => 0
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P19
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P19
def initialValues : Nat → Nat
  | 0 => 0xaf15a00000000000000000002000000000000000788ea0000000000000000000200000000000000054dd500000000000000000001000000000000000bcb6b00000000000000000002000000000000000389f6000000000000000000010000000000000007c0c60000000000000000000100000000000000091c510000000000000000000200000000000000067b4000000000000000000001000000000000000cedf8000000000000000000020000000000000000847c0000000000000000000100000000000000085459000000000000000000020000000000000003d38700000000000000000001000000000000000a888c00000000000000000002000000000000000a4f5300000000000000000002000000000000000d6153000000000000000000020000000000000008c6c700000000000000000002000000000000000eac51000000000000000000030000000000000000000000000000000000000000
  | 1 => 0x2376670000000000000000000600000000000000204b1c00000000000000000007000000000000002b870a00000000000000000007000000000000001f4d9200000000000000000005000000000000000db65e000000000000000000050000000000000023a8d700000000000000000007000000000000001a4ec60000000000000000000500000000000000207cd500000000000000000006000000000000002218fa000000000000000000060000000000000022388b00000000000000000007000000000000000b66780000000000000000000300000000000000211809000000000000000000070000000000000021170f00000000000000000006000000000000001e64b500000000000000000005000000000000001b584c00000000000000000005000000000000001d3826000000000000000000050000000000000011d775000000000000000000040000000000000020915500000000000000000007
  | 2 => 0x71704500000000000000000015000000000000006194990000000000000000001300000000000000798ae4000000000000000000150000000000000066327a00000000000000000014000000000000007ee4be00000000000000000019000000000000007fa6b8000000000000000000160000000000000067ad33000000000000000000130000000000000070b3db00000000000000000015000000000000008eba2500000000000000000019000000000000007292de00000000000000000015000000000000007fe8b1000000000000000000180000000000000064bd250000000000000000001400000000000000807ad9000000000000000000180000000000000061cb3f000000000000000000130000000000000073827700000000000000000016000000000000007d1b0500000000000000000019000000000000007b792500000000000000000017000000000000006749a500000000000000000013
  | 3 => 0x2250852000000000000000000680000000000000208cbb800000000000000000064000000000000020d612c000000000000000000610000000000000219dfff00000000000000000065000000000000020e703100000000000000000063000000000000021b729f00000000000000000064000000000000020fc9fe00000000000000000064000000000000020f94d5000000000000000000630000000000000220a73a00000000000000000064000000000000020e96cd0000000000000000006100000000000001f508fb00000000000000000060000000000000023ce5f40000000000000000006b0000000000000226040f0000000000000000006500000000000002310af200000000000000000067000000000000022e55ef00000000000000000066000000000000020f983500000000000000000062000000000000021ed7ec0000000000000000006500000000000002102d4200000000000000000061
  | 4 => 0x948de63000000000000000001bb000000000000096b8225000000000000000001c700000000000009372bed000000000000000001ba00000000000009584c97000000000000000001bf0000000000000979ab43000000000000000001c500000000000009641dff000000000000000001bf00000000000009214992000000000000000001b800000000000009608b66000000000000000001c2000000000000093a94b5000000000000000001bc0000000000000960fc77000000000000000001c1000000000000093e407b000000000000000001bc00000000000009601522000000000000000001be0000000000000943f096000000000000000001ba000000000000094556e7000000000000000001bb000000000000094c1057000000000000000001bc000000000000093010e9000000000000000001be00000000000009429d67000000000000000001ba000000000000092f27a0000000000000000001bc
  | 5 => 0x29045ba3000000000000000007ac000000000000289a0a6d0000000000000000079900000000000028bc5ca4000000000000000007a400000000000028c466aa000000000000000007a000000000000028dcc214000000000000000007a500000000000028bec444000000000000000007a000000000000028cf0d90000000000000000007a500000000000028a0c71b0000000000000000079f00000000000028c0b919000000000000000007a400000000000028accd820000000000000000079c00000000000028d2b34d000000000000000007a700000000000028bfcda0000000000000000007a100000000000028a1262f000000000000000007a200000000000028b344030000000000000000079c00000000000028c23e6b000000000000000007a300000000000028db64a1000000000000000007ab00000000000028a69048000000000000000007a000000000000028df5fe1000000000000000007a8
  | 6 => 0xb397cdb00000000000000000219a000000000000b380e70f000000000000000021a0000000000000b34359bf00000000000000002191000000000000b391e2c30000000000000000219b000000000000b36a418e00000000000000002193000000000000b3472f2400000000000000002194000000000000b34e606c00000000000000002192000000000000b34cc74c00000000000000002199000000000000b3669d530000000000000000219c000000000000b338d45200000000000000002190000000000000b374e72a00000000000000002196000000000000b37b23a40000000000000000219c000000000000b328caf600000000000000002194000000000000b35716c700000000000000002197000000000000b374648d00000000000000002199000000000000b38af09b0000000000000000219b000000000000b387643d0000000000000000219b000000000000b38677e300000000000000002194
  | 7 => 0x31628256b000000000000000093ed0000000000031673733d000000000000000093fd0000000000031635c76d000000000000000093f50000000000031650f371000000000000000093f7000000000003163e0958000000000000000093fb0000000000031664eb4a000000000000000093fe00000000000316322693000000000000000093f5000000000003164f4421000000000000000093fe0000000000031664bde5000000000000000093fb0000000000031674fcda00000000000000009405000000000003163f9848000000000000000093f1000000000003164815db000000000000000093fb000000000003166097e3000000000000000093fe0000000000031638caa9000000000000000093f600000000000316667870000000000000000093fa000000000003165cd2eb000000000000000093f8000000000003167b7dc4000000000000000093fa000000000003165d55fe000000000000000093f7
  | 8 => 0xd987973b800000000000000028bb200000000000d9874467e00000000000000028ba400000000000d98591c3200000000000000028ba900000000000d985b111700000000000000028ba100000000000d986c0dda00000000000000028bad00000000000d9841063e00000000000000028b9e00000000000d9870497e00000000000000028bac00000000000d989fd21f00000000000000028bae00000000000d983843c200000000000000028ba100000000000d985ebbff00000000000000028b9c00000000000d9862e59900000000000000028baa00000000000d9857fc6500000000000000028ba600000000000d98377e0100000000000000028ba600000000000d9842ae2d00000000000000028ba000000000000d981255fd00000000000000028b9e00000000000d988821b500000000000000028baa00000000000d9873d8f000000000000000028ba200000000000d987167cb00000000000000028ba6
  | 9 => 0x3bddb5bae7000000000000000b358100000000003bddde2dec000000000000000b358700000000003bddad8780000000000000000b358100000000003bdd9bafd5000000000000000b358300000000003bdda6d1ee000000000000000b358100000000003bde148c97000000000000000b359400000000003bddc4e046000000000000000b357e00000000003bdde75d35000000000000000b358500000000003bdde6bc10000000000000000b359000000000003bde1b7fe1000000000000000b359100000000003bddaae7ec000000000000000b358100000000003bde0b2296000000000000000b359100000000003bddbcaa50000000000000000b358500000000003bde107da0000000000000000b359300000000003bdd904480000000000000000b358600000000003bde018179000000000000000b358c00000000003bde13fff1000000000000000b358a00000000003bddc136ee000000000000000b357f
  | 10 => 0x107a0a4c6a400000000000000315c3e000000000107a143e54000000000000000315c4a000000000107a0e0f22600000000000000315c3e000000000107a09e9beb00000000000000315c3d000000000107a0e9aaab00000000000000315c47000000000107a08a584900000000000000315c2d000000000107a0b1dedf00000000000000315c3a000000000107a0eea72a00000000000000315c3c000000000107a0b70d9a00000000000000315c3a000000000107a0e042be00000000000000315c33000000000107a06baf0c00000000000000315c33000000000107a0b40db200000000000000315c37000000000107a0c014ad00000000000000315c3f000000000107a1241a6b00000000000000315c3c000000000107a0f3ada400000000000000315c47000000000107a091862f00000000000000315c31000000000107a0acc7d000000000000000315c33000000000107a0db8b2e00000000000000315c3e
  | 11 => 0x7cfb0062f7000000000000003b227700000000007cfb3d4f1f000000000000003b227600000000007cfb34be7d000000000000003b227e00000000007cfb28a63a000000000000003b227c00000000007cfb444732000000000000003b228100000000007cfb39423d000000000000003b228200000000007cfb4003bd000000000000003b228600000000007cfb21656f000000000000003b227100000000007cfb1ed2af000000000000003b227d00000000007cfaf539dc000000000000003b226900000000007cfb3f322b000000000000003b228b00000000007cfb495302000000000000003b228400000000007cfb203dc5000000000000003b227d00000000007cfb1b9669000000000000003b226b00000000007cfb1afae6000000000000003b227800000000007cfb53beb8000000000000003b228f00000000007cfb2598ff000000000000003b227e00000000007cfb2e8d2e000000000000003b2276
  | _ => 0
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P19
def branches (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : Nat → Nat → Nat
  | 0,_ => a0
  | 1,_ => a1
  | 2,_ => a2
  | 3,_ => a3
  | 4,_ => a4
  | 5,_ => a5
  | 6,_ => a6
  | 7,_ => a7
  | 8,_ => a8
  | 9,_ => a9
  | 10,_ => a10
  | 11,_ => a11
  | _,_ => 0
theorem branchEq : load1 = branches (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 18 565248 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 18 565248 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 18 565248 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 18 565248 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 18 565248 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 18 565248 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 18 565248 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 18 565248 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 18 565248 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 18 565248 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 18 565248 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branch11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 11 20 = a11 := rfl
theorem saved11 : load1 11 20 = key11.decode 18 565248 (root11.val-1) :=
  (congrFun (congrFun branchEq 11) 20).trans (branch11 (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) (i : Nat) (hi : 12 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i 20 = 0 := by
  have : i = (i-12)+12 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 12 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 18 565248 (root0.val-1)) (key1.decode 18 565248 (root1.val-1)) (key2.decode 18 565248 (root2.val-1)) (key3.decode 18 565248 (root3.val-1)) (key4.decode 18 565248 (root4.val-1)) (key5.decode 18 565248 (root5.val-1)) (key6.decode 18 565248 (root6.val-1)) (key7.decode 18 565248 (root7.val-1)) (key8.decode 18 565248 (root8.val-1)) (key9.decode 18 565248 (root9.val-1)) (key10.decode 18 565248 (root10.val-1)) (key11.decode 18 565248 (root11.val-1)) i hi)
end Astra.P19
end
