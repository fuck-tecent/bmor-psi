import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms17P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored936 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 936))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node936 : Batch plan17 936 968 := .node 936 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 936) stored936 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored968 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 968))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node968 : Batch plan17 968 1000 := .node 968 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 968) stored968 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1000 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1000))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1000 : Batch plan17 1000 1032 := .node 1000 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1000) stored1000 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1032 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1032))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1032 : Batch plan17 1032 1064 := .node 1032 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1032) stored1032 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1064 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 1064))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1064 : Batch plan17 1064 1080 := .node 1064 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 1064) stored1064 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1080 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 1080))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1080 : Batch plan17 1080 1088 := .node 1080 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 1080) stored1080 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1088 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 1088))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1088 : Batch plan17 1088 1092 := .node 1088 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 1088) stored1088 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan17 936 1092 :=
  (Batch.join (Batch.join node936 (Batch.join node968 node1000)) (Batch.join (Batch.join node1032 node1064) (Batch.join node1080 node1088)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1092 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1092))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1092 : Batch plan17 1092 1124 := .node 1092 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1092) stored1092 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1124 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1124))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1124 : Batch plan17 1124 1156 := .node 1124 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1124) stored1124 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1156 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1156))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1156 : Batch plan17 1156 1188 := .node 1156 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1156) stored1156 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1188 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1188))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1188 : Batch plan17 1188 1220 := .node 1188 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1188) stored1188 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1220 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 1220))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1220 : Batch plan17 1220 1236 := .node 1220 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 1220) stored1220 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1236 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 1236))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1236 : Batch plan17 1236 1244 := .node 1236 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 1236) stored1236 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1244 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 1244))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1244 : Batch plan17 1244 1248 := .node 1244 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 1244) stored1244 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan17 1092 1248 :=
  (Batch.join (Batch.join node1092 (Batch.join node1124 node1156)) (Batch.join (Batch.join node1188 node1220) (Batch.join node1236 node1244)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1248 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1248))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1248 : Batch plan17 1248 1280 := .node 1248 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1248) stored1248 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1280 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1280))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1280 : Batch plan17 1280 1312 := .node 1280 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1280) stored1280 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1312 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1312))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1312 : Batch plan17 1312 1344 := .node 1312 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1312) stored1312 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1344 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1344))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1344 : Batch plan17 1344 1376 := .node 1344 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 1344) stored1344 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1376 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 1376))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1376 : Batch plan17 1376 1392 := .node 1376 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 1376) stored1376 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1392 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 1392))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1392 : Batch plan17 1392 1400 := .node 1392 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 1392) stored1392 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1400 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 1400))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1400 : Batch plan17 1400 1404 := .node 1400 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 1400) stored1400 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan17 1248 1404 :=
  (Batch.join (Batch.join node1248 (Batch.join node1280 node1312)) (Batch.join (Batch.join node1344 node1376) (Batch.join node1392 node1400)))
end Astra.P17
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1404 := held (ensure (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1404))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1404 : Batch plan17 1404 1436 := .node 1404 5 (liftChecked (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1404) stored1404 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1436 := held (ensure (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1436))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1436 : Batch plan17 1436 1468 := .node 1436 5 (liftChecked (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1436) stored1436 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1468 := held (ensure (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1468))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1468 : Batch plan17 1468 1500 := .node 1468 5 (liftChecked (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1468) stored1468 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1500 := held (ensure (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1500))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1500 : Batch plan17 1500 1532 := .node 1500 5 (liftChecked (Archive.down8 2097152 4) (Archive.up8 2097152 4) (actual plan17 5 1500) stored1500 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1532 := held (ensure (Archive.down8 1048576 4) (Archive.up8 1048576 4) (actual plan17 4 1532))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1532 : Batch plan17 1532 1548 := .node 1532 4 (liftChecked (Archive.down8 1048576 4) (Archive.up8 1048576 4) (actual plan17 4 1532) stored1532 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1548 := held (ensure (Archive.down8 524288 4) (Archive.up8 524288 4) (actual plan17 3 1548))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1548 : Batch plan17 1548 1556 := .node 1548 3 (liftChecked (Archive.down8 524288 4) (Archive.up8 524288 4) (actual plan17 3 1548) stored1548 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1556 := held (ensure (Archive.down8 262144 4) (Archive.up8 262144 4) (actual plan17 2 1556))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1556 : Batch plan17 1556 1560 := .node 1556 2 (liftChecked (Archive.down8 262144 4) (Archive.up8 262144 4) (actual plan17 2 1556) stored1556 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan17 1404 1560 :=
  (Batch.join (Batch.join node1404 (Batch.join node1436 node1468)) (Batch.join (Batch.join node1500 node1532) (Batch.join node1548 node1556)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1560 := held (ensure (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1560))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1560 : Batch plan17 1560 1592 := .node 1560 5 (liftChecked (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1560) stored1560 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1592 := held (ensure (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1592))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1592 : Batch plan17 1592 1624 := .node 1592 5 (liftChecked (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1592) stored1592 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1624 := held (ensure (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1624))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1624 : Batch plan17 1624 1656 := .node 1624 5 (liftChecked (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1624) stored1624 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1656 := held (ensure (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1656))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1656 : Batch plan17 1656 1688 := .node 1656 5 (liftChecked (Archive.down8 2097152 2) (Archive.up8 2097152 2) (actual plan17 5 1656) stored1656 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1688 := held (ensure (Archive.down8 1048576 2) (Archive.up8 1048576 2) (actual plan17 4 1688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1688 : Batch plan17 1688 1704 := .node 1688 4 (liftChecked (Archive.down8 1048576 2) (Archive.up8 1048576 2) (actual plan17 4 1688) stored1688 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1704 := held (ensure (Archive.down8 524288 2) (Archive.up8 524288 2) (actual plan17 3 1704))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1704 : Batch plan17 1704 1712 := .node 1704 3 (liftChecked (Archive.down8 524288 2) (Archive.up8 524288 2) (actual plan17 3 1704) stored1704 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1712 := held (ensure (Archive.down8 262144 2) (Archive.up8 262144 2) (actual plan17 2 1712))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1712 : Batch plan17 1712 1716 := .node 1712 2 (liftChecked (Archive.down8 262144 2) (Archive.up8 262144 2) (actual plan17 2 1712) stored1712 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan17 1560 1716 :=
  (Batch.join (Batch.join node1560 (Batch.join node1592 node1624)) (Batch.join (Batch.join node1656 node1688) (Batch.join node1704 node1712)))
end Astra.P17
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1716 : Batch plan17 1716 1748 := .node 1716 5 (held (actual plan17 5 1716))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1748 : Batch plan17 1748 1764 := .node 1748 4 (held (actual plan17 4 1748))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1764 : Batch plan17 1764 1780 := .node 1764 4 (held (actual plan17 4 1764))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1780 : Batch plan17 1780 1796 := .node 1780 4 (held (actual plan17 4 1780))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1796 : Batch plan17 1796 1812 := .node 1796 4 (held (actual plan17 4 1796))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1812 : Batch plan17 1812 1820 := .node 1812 3 (held (actual plan17 3 1812))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1820 : Batch plan17 1820 1828 := .node 1820 3 (held (actual plan17 3 1820))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1828 : Batch plan17 1828 1836 := .node 1828 3 (held (actual plan17 3 1828))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1836 : Batch plan17 1836 1844 := .node 1836 3 (held (actual plan17 3 1836))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1844 : Batch plan17 1844 1852 := .node 1844 3 (held (actual plan17 3 1844))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1852 : Batch plan17 1852 1860 := .node 1852 3 (held (actual plan17 3 1852))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1860 : Batch plan17 1860 1868 := .node 1860 3 (held (actual plan17 3 1860))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1868 : Batch plan17 1868 1872 := .node 1868 2 (held (actual plan17 2 1868))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate11 : Batch plan17 1716 1872 :=
  (Batch.join (Batch.join (Batch.join node1716 (Batch.join node1748 node1764)) (Batch.join node1780 (Batch.join node1796 node1812))) (Batch.join (Batch.join node1820 (Batch.join node1828 node1836)) (Batch.join (Batch.join node1844 node1852) (Batch.join node1860 node1868))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1872 : Batch plan17 1872 1880 := .node 1872 3 (held (actual plan17 3 1872))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1880 : Batch plan17 1880 1888 := .node 1880 3 (held (actual plan17 3 1880))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1888 : Batch plan17 1888 1896 := .node 1888 3 (held (actual plan17 3 1888))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1896 : Batch plan17 1896 1904 := .node 1896 3 (held (actual plan17 3 1896))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1904 : Batch plan17 1904 1908 := .node 1904 2 (held (actual plan17 2 1904))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1908 : Batch plan17 1908 1912 := .node 1908 2 (held (actual plan17 2 1908))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1912 : Batch plan17 1912 1916 := .node 1912 2 (held (actual plan17 2 1912))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1916 : Batch plan17 1916 1920 := .node 1916 2 (held (actual plan17 2 1916))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1920 : Batch plan17 1920 1924 := .node 1920 2 (held (actual plan17 2 1920))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1924 : Batch plan17 1924 1928 := .node 1924 2 (held (actual plan17 2 1924))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1928 : Batch plan17 1928 1932 := .node 1928 2 (held (actual plan17 2 1928))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1932 : Batch plan17 1932 1964 := .node 1932 5 (held (actual plan17 5 1932))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1964 : Batch plan17 1964 1996 := .node 1964 5 (held (actual plan17 5 1964))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1996 : Batch plan17 1996 2028 := .node 1996 5 (held (actual plan17 5 1996))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate12 : Batch plan17 1872 2028 :=
  (Batch.join (Batch.join (Batch.join node1872 (Batch.join node1880 node1888)) (Batch.join (Batch.join node1896 node1904) (Batch.join node1908 node1912))) (Batch.join (Batch.join node1916 (Batch.join node1920 node1924)) (Batch.join (Batch.join node1928 node1932) (Batch.join node1964 node1996))))
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P17
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 156 0 plate0
  | 1 => panel 156 1 plate1
  | 2 => panel 156 2 plate2
  | 3 => panel 156 3 plate3
  | 4 => panel 156 4 plate4
  | 5 => panel 156 5 plate5
  | 6 => panel 156 6 plate6
  | 7 => panel 156 7 plate7
  | 8 => panel 156 8 plate8
  | 9 => panel 156 9 plate9
  | 10 => panel 156 10 plate10
  | 11 => panel 156 11 plate11
  | 12 => panel 156 12 plate12
  | _ => fun _ => 0
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P17
def fee1 : Nat → Nat
  | 0 => 26
  | 1 => 82
  | 2 => 267
  | 3 => 1107
  | 4 => 4431
  | 5 => 17449
  | 6 => 68549
  | 7 => 270115
  | 8 => 1064348
  | 9 => 4193206
  | 10 => 16519527
  | 11 => 65081263
  | 12 => 57873281
  | _ => 0
def key0 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 16 638976 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 16 638976 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 16 638976 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 16 638976 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 16 638976 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 16 638976 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 16 638976 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 16 638976 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 16 638976 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨2,8,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 16 638976 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 16 638976 (fee1 10) key10 (source 10 20))
def key11 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root11 := held (precode 16 638976 (fee1 11) key11 (source 11 20))
def key12 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root12 := held (precode 16 638976 (fee1 12) key12 (source 12 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 16 638976 (root0.val-1)
  | 1,_ => key1.decode 16 638976 (root1.val-1)
  | 2,_ => key2.decode 16 638976 (root2.val-1)
  | 3,_ => key3.decode 16 638976 (root3.val-1)
  | 4,_ => key4.decode 16 638976 (root4.val-1)
  | 5,_ => key5.decode 16 638976 (root5.val-1)
  | 6,_ => key6.decode 16 638976 (root6.val-1)
  | 7,_ => key7.decode 16 638976 (root7.val-1)
  | 8,_ => key8.decode 16 638976 (root8.val-1)
  | 9,_ => key9.decode 16 638976 (root9.val-1)
  | 10,_ => key10.decode 16 638976 (root10.val-1)
  | 11,_ => key11.decode 16 638976 (root11.val-1)
  | 12,_ => key12.decode 16 638976 (root12.val-1)
  | _,_ => 0
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P17
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P17
def initialValues : Nat → Nat
  | 0 => 0x17ca400000000000000000001000000000000000db4eb00000000000000000002000000000000000e61d10000000000000000000200000000000000069d48000000000000000000010000000000000009f364000000000000000000020000000000000009a5f700000000000000000001000000000000000939de00000000000000000002000000000000000b322c00000000000000000002000000000000000d9bd100000000000000000002000000000000000a3f0f000000000000000000020000000000000009784600000000000000000002000000000000000bf665000000000000000000020000000000000000000000000000000000000001000000000000000be8cb00000000000000000002000000000000000e73b500000000000000000002
  | 1 => 0x2064580000000000000000000600000000000000234504000000000000000000060000000000000015f336000000000000000000040000000000000014e14b000000000000000000040000000000000024c44900000000000000000006000000000000002088da000000000000000000060000000000000020b1490000000000000000000500000000000000197df300000000000000000004000000000000001e8376000000000000000000060000000000000027206c000000000000000000050000000000000016bc08000000000000000000040000000000000028a16600000000000000000006000000000000001d13dd000000000000000000050000000000000017c4a800000000000000000005000000000000001261f5000000000000000000040000000000000026742000000000000000000006
  | 2 => 0x599e090000000000000000000f000000000000005d9dd4000000000000000000100000000000000072ac980000000000000000001400000000000000635c8a0000000000000000001000000000000000579f620000000000000000000f0000000000000066307300000000000000000011000000000000006735900000000000000000001200000000000000783eb4000000000000000000120000000000000058938100000000000000000010000000000000005c1e0300000000000000000010000000000000004fd0910000000000000000000f000000000000004663f90000000000000000000e000000000000005ff5d1000000000000000000110000000000000073da850000000000000000001200000000000000718f4f0000000000000000001300000000000000676a9100000000000000000011
  | 3 => 0x1a4af0500000000000000000047000000000000018fe03700000000000000000042000000000000019f86c20000000000000000004600000000000001adf28e00000000000000000047000000000000019ce6d80000000000000000004500000000000001926d8700000000000000000044000000000000019e9b6e000000000000000000440000000000000174e8230000000000000000004000000000000001af4d2a0000000000000000004800000000000001980e3300000000000000000045000000000000019ec2cd0000000000000000004600000000000001a6e0350000000000000000004900000000000001afc29300000000000000000048000000000000018c99a40000000000000000004100000000000001a01df90000000000000000004400000000000001b68e0600000000000000000047
  | 4 => 0x64e66aa0000000000000000011100000000000006692e1900000000000000000116000000000000068305eb00000000000000000114000000000000067e7369000000000000000001160000000000000694a96c000000000000000001180000000000000662c2a6000000000000000001160000000000000693f151000000000000000001190000000000000660e96c0000000000000000011500000000000006727277000000000000000001140000000000000668ed350000000000000000011600000000000006850af9000000000000000001160000000000000654c4800000000000000000010f000000000000067ff4ff00000000000000000116000000000000066a5c6500000000000000000114000000000000067c4a9300000000000000000116000000000000067413b800000000000000000113
  | 5 => 0x195e3379000000000000000004460000000000001931571f00000000000000000440000000000000195359770000000000000000044400000000000019555c7a000000000000000004400000000000001951eb9d0000000000000000043d0000000000001966ef0a000000000000000004440000000000001982f24b000000000000000004450000000000001955a6ea0000000000000000044300000000000019475bb1000000000000000004400000000000001968ac5d000000000000000004440000000000001940377900000000000000000440000000000000196dffec00000000000000000448000000000000193b41450000000000000000043e0000000000001979905500000000000000000449000000000000194edc590000000000000000043e00000000000019586bff00000000000000000445
  | 6 => 0x63c11498000000000000000010c000000000000063d260e8000000000000000010c000000000000063d0dd2c000000000000000010c000000000000063b60b0d000000000000000010be00000000000063819097000000000000000010bb00000000000063bf2d93000000000000000010bd0000000000006370a303000000000000000010b3000000000000639cff13000000000000000010bb0000000000006379b0c9000000000000000010ba00000000000063e6c9a8000000000000000010c4000000000000639e0e97000000000000000010bb0000000000006392cb45000000000000000010ba00000000000063a99826000000000000000010bf00000000000063a21ebb000000000000000010b7000000000000639fa5ad000000000000000010be000000000000639e4431000000000000000010ba
  | 7 => 0x1889d60b1000000000000000041ec00000000000188a7ba52000000000000000041ee000000000001889a8a7d000000000000000041ea000000000001890591c0000000000000000041f700000000000188b92b2e000000000000000041f2000000000001888a462e000000000000000041ed00000000000188bd34de000000000000000041f600000000000188a8be30000000000000000041f200000000000188f1c6a5000000000000000041fa000000000001889cc2ef000000000000000041e700000000000188d1d159000000000000000041f600000000000188eb6fb2000000000000000041f400000000000188c3f754000000000000000041f500000000000188e69c85000000000000000041f600000000000188dd6e55000000000000000041f500000000000188ed7f58000000000000000041f6
  | 8 => 0x60b77a134000000000000000103d80000000000060b5510fc000000000000000103d60000000000060bb915be000000000000000103e00000000000060b701eee000000000000000103d40000000000060bd1f24c000000000000000103e20000000000060b70605a000000000000000103d90000000000060bf614eb000000000000000103e60000000000060b8f4908000000000000000103d90000000000060ba4cc97000000000000000103d90000000000060b8c77a7000000000000000103dd0000000000060b915f1d000000000000000103d80000000000060bba3782000000000000000103db0000000000060b907e9b000000000000000103d70000000000060b8db717000000000000000103d60000000000060b7b5c6a000000000000000103d30000000000060b6fadf4000000000000000103d7
  | 9 => 0x17d0f04fc70000000000000003ffc1000000000017d0e129250000000000000003ffc0000000000017d088601b0000000000000003ffaf000000000017d0e817720000000000000003ffba000000000017d12c93e90000000000000003ffbc000000000017d0ff8c360000000000000003ffc2000000000017d11ed5ca0000000000000003ffb8000000000017d0c92f370000000000000003ffba000000000017d0b19caa0000000000000003ffb2000000000017d14747570000000000000003ffc8000000000017d0eac0590000000000000003ffb9000000000017d0f35fc30000000000000003ffbb000000000017d0ee67f00000000000000003ffbd000000000017d0b8c1790000000000000003ffba000000000017d0e14b140000000000000003ffbc000000000017d0ce725c0000000000000003ffbb
  | 10 => 0x5dd383c57a000000000000000fc11900000000005dd3936c2d000000000000000fc11a00000000005dd329deaf000000000000000fc11b00000000005dd3486879000000000000000fc11700000000005dd3277b94000000000000000fc10700000000005dd3dfaf4e000000000000000fc12200000000005dd38247e0000000000000000fc11100000000005dd36cf2a0000000000000000fc11b00000000005dd37e526f000000000000000fc11c00000000005dd31a3598000000000000000fc10600000000005dd32e4955000000000000000fc11200000000005dd3a82c6e000000000000000fc11700000000005dd396b08b000000000000000fc11b00000000005dd34a9734000000000000000fc11500000000005dd3215068000000000000000fc11200000000005dd3c9592d000000000000000fc120
  | 11 => 0x171a47689bf000000000000003e10fb000000000171a400a672000000000000003e10f0000000000171a42310f3000000000000003e10f9000000000171a481e8b0000000000000003e1104000000000171a4e98cd7000000000000003e110f000000000171a3feab37000000000000003e10e5000000000171a4558812000000000000003e10fb000000000171a4376d9e000000000000003e10f6000000000171a40cc647000000000000003e10f4000000000171a4d4ca55000000000000003e110c000000000171a47f2688000000000000003e1107000000000171a459da83000000000000003e10f6000000000171a3c04d39000000000000003e10ea000000000171a4c3dacf000000000000003e110a000000000171a43f65ef000000000000003e10fd000000000171a44daed5000000000000003e10f4
  | 12 => 0x6c4f50995f0000000000000037313f00000000006c4f1754430000000000000037313e00000000006c4f2a7be70000000000000037313d00000000006c4f1ffe350000000000000037313300000000006c4f01c5820000000000000037312300000000006c4f0ed7d50000000000000037313b00000000006c4f4365890000000000000037314000000000006c4f38f25c0000000000000037314000000000006c4f2560e90000000000000037314000000000006c4f3b44c20000000000000037313500000000006c4f4ae2cd0000000000000037313c00000000006c4f0c1ed10000000000000037313300000000006c4ef87a8b0000000000000037313600000000006c4ef475e50000000000000037312500000000006c4f287ecc0000000000000037313800000000006c4f3e172a0000000000000037313f
  | _ => 0
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P17
def branches (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : Nat → Nat → Nat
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
  | 12,_ => a12
  | _,_ => 0
theorem branchEq : load1 = branches (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 16 638976 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 16 638976 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 16 638976 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 16 638976 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 16 638976 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 16 638976 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 16 638976 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 16 638976 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 16 638976 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 16 638976 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 16 638976 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 11 20 = a11 := rfl
theorem saved11 : load1 11 20 = key11.decode 16 638976 (root11.val-1) :=
  (congrFun (congrFun branchEq 11) 20).trans (branch11 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branch12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 12 20 = a12 := rfl
theorem saved12 : load1 12 20 = key12.decode 16 638976 (root12.val-1) :=
  (congrFun (congrFun branchEq 12) 20).trans (branch12 (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) (i : Nat) (hi : 13 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i 20 = 0 := by
  have : i = (i-13)+13 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 13 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 16 638976 (root0.val-1)) (key1.decode 16 638976 (root1.val-1)) (key2.decode 16 638976 (root2.val-1)) (key3.decode 16 638976 (root3.val-1)) (key4.decode 16 638976 (root4.val-1)) (key5.decode 16 638976 (root5.val-1)) (key6.decode 16 638976 (root6.val-1)) (key7.decode 16 638976 (root7.val-1)) (key8.decode 16 638976 (root8.val-1)) (key9.decode 16 638976 (root9.val-1)) (key10.decode 16 638976 (root10.val-1)) (key11.decode 16 638976 (root11.val-1)) (key12.decode 16 638976 (root12.val-1)) i hi)
end Astra.P17
end
