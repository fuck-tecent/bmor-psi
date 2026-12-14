import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms13P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1266 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1266))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1266 : Batch plan13 1266 1298 := .node 1266 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1266) stored1266 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1298 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1298))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1298 : Batch plan13 1298 1330 := .node 1298 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1298) stored1298 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1330 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1330))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1330 : Batch plan13 1330 1362 := .node 1330 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1330) stored1330 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1362 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1362))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1362 : Batch plan13 1362 1394 := .node 1362 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1362) stored1362 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1394 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1394))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1394 : Batch plan13 1394 1426 := .node 1394 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1394) stored1394 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1426 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1426))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1426 : Batch plan13 1426 1458 := .node 1426 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1426) stored1426 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1458 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1458))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1458 : Batch plan13 1458 1474 := .node 1458 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1458) stored1458 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1474 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1474))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1474 : Batch plan13 1474 1476 := .node 1474 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1474) stored1474 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1476 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1476))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1476 : Batch plan13 1476 1477 := .node 1476 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1476) stored1476 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan13 1266 1477 :=
  (Batch.join (Batch.join (Batch.join node1266 node1298) (Batch.join node1330 node1362)) (Batch.join (Batch.join node1394 node1426) (Batch.join node1458 (Batch.join node1474 node1476))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1477 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1477))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1477 : Batch plan13 1477 1509 := .node 1477 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1477) stored1477 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1509 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1509))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1509 : Batch plan13 1509 1541 := .node 1509 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1509) stored1509 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1541 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1541))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1541 : Batch plan13 1541 1573 := .node 1541 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1541) stored1541 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1573 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1573))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1573 : Batch plan13 1573 1605 := .node 1573 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1573) stored1573 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1605 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1605))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1605 : Batch plan13 1605 1637 := .node 1605 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1605) stored1605 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1637 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1637))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1637 : Batch plan13 1637 1669 := .node 1637 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1637) stored1637 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1669 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1669))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1669 : Batch plan13 1669 1685 := .node 1669 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1669) stored1669 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1685 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1685))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1685 : Batch plan13 1685 1687 := .node 1685 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1685) stored1685 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1687 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1687))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1687 : Batch plan13 1687 1688 := .node 1687 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1687) stored1687 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan13 1477 1688 :=
  (Batch.join (Batch.join (Batch.join node1477 node1509) (Batch.join node1541 node1573)) (Batch.join (Batch.join node1605 node1637) (Batch.join node1669 (Batch.join node1685 node1687))))
end Astra.P13
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1688 := held (ensure (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1688 : Batch plan13 1688 1720 := .node 1688 5 (liftChecked (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1688) stored1688 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1720 := held (ensure (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1720))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1720 : Batch plan13 1720 1752 := .node 1720 5 (liftChecked (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1720) stored1720 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1752 := held (ensure (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1752))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1752 : Batch plan13 1752 1784 := .node 1752 5 (liftChecked (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1752) stored1752 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1784 := held (ensure (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1784))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1784 : Batch plan13 1784 1816 := .node 1784 5 (liftChecked (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1784) stored1784 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1816 := held (ensure (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1816))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1816 : Batch plan13 1816 1848 := .node 1816 5 (liftChecked (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1816) stored1816 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1848 := held (ensure (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1848))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1848 : Batch plan13 1848 1880 := .node 1848 5 (liftChecked (Archive.down8 1572864 4) (Archive.up8 1572864 4) (actual plan13 5 1848) stored1848 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1880 := held (ensure (Archive.down8 786432 4) (Archive.up8 786432 4) (actual plan13 4 1880))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1880 : Batch plan13 1880 1896 := .node 1880 4 (liftChecked (Archive.down8 786432 4) (Archive.up8 786432 4) (actual plan13 4 1880) stored1880 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1896 := held (ensure (Archive.down8 98304 4) (Archive.up8 98304 4) (actual plan13 1 1896))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1896 : Batch plan13 1896 1898 := .node 1896 1 (liftChecked (Archive.down8 98304 4) (Archive.up8 98304 4) (actual plan13 1 1896) stored1896 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1898 := held (ensure (Archive.down8 49152 4) (Archive.up8 49152 4) (actual plan13 0 1898))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1898 : Batch plan13 1898 1899 := .node 1898 0 (liftChecked (Archive.down8 49152 4) (Archive.up8 49152 4) (actual plan13 0 1898) stored1898 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan13 1688 1899 :=
  (Batch.join (Batch.join (Batch.join node1688 node1720) (Batch.join node1752 node1784)) (Batch.join (Batch.join node1816 node1848) (Batch.join node1880 (Batch.join node1896 node1898))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1899 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1899))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1899 : Batch plan13 1899 1931 := .node 1899 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1899) stored1899 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1931 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1931))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1931 : Batch plan13 1931 1963 := .node 1931 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1931) stored1931 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1963 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1963))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1963 : Batch plan13 1963 1995 := .node 1963 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1963) stored1963 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1995 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1995))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1995 : Batch plan13 1995 2027 := .node 1995 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 1995) stored1995 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2027 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2027))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2027 : Batch plan13 2027 2059 := .node 2027 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2027) stored2027 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2059 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2059))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2059 : Batch plan13 2059 2091 := .node 2059 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2059) stored2059 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2091 := held (ensure (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2091))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2091 : Batch plan13 2091 2107 := .node 2091 4 (liftChecked (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2091) stored2091 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2107 := held (ensure (Archive.down8 98304 2) (Archive.up8 98304 2) (actual plan13 1 2107))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2107 : Batch plan13 2107 2109 := .node 2107 1 (liftChecked (Archive.down8 98304 2) (Archive.up8 98304 2) (actual plan13 1 2107) stored2107 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2109 := held (ensure (Archive.down8 49152 2) (Archive.up8 49152 2) (actual plan13 0 2109))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2109 : Batch plan13 2109 2110 := .node 2109 0 (liftChecked (Archive.down8 49152 2) (Archive.up8 49152 2) (actual plan13 0 2109) stored2109 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan13 1899 2110 :=
  (Batch.join (Batch.join (Batch.join node1899 node1931) (Batch.join node1963 node1995)) (Batch.join (Batch.join node2027 node2059) (Batch.join node2091 (Batch.join node2107 node2109))))
end Astra.P13
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2110 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2110))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2110 : Batch plan13 2110 2142 := .node 2110 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2110) stored2110 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2142 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2142))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2142 : Batch plan13 2142 2174 := .node 2142 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2142) stored2142 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2174 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2174))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2174 : Batch plan13 2174 2206 := .node 2174 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2174) stored2174 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2206 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2206))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2206 : Batch plan13 2206 2238 := .node 2206 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2206) stored2206 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2238 := held (ensure (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2238))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2238 : Batch plan13 2238 2270 := .node 2238 5 (liftChecked (Archive.down8 1572864 2) (Archive.up8 1572864 2) (actual plan13 5 2238) stored2238 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2270 := held (ensure (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2270))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2270 : Batch plan13 2270 2286 := .node 2270 4 (liftChecked (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2270) stored2270 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2286 := held (ensure (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2286))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2286 : Batch plan13 2286 2302 := .node 2286 4 (liftChecked (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2286) stored2286 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2302 := held (ensure (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2302))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2302 : Batch plan13 2302 2318 := .node 2302 4 (liftChecked (Archive.down8 786432 2) (Archive.up8 786432 2) (actual plan13 4 2302) stored2302 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2318 := held (ensure (Archive.down8 98304 2) (Archive.up8 98304 2) (actual plan13 1 2318))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2318 : Batch plan13 2318 2320 := .node 2318 1 (liftChecked (Archive.down8 98304 2) (Archive.up8 98304 2) (actual plan13 1 2318) stored2318 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2320 := held (ensure (Archive.down8 49152 2) (Archive.up8 49152 2) (actual plan13 0 2320))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2320 : Batch plan13 2320 2321 := .node 2320 0 (liftChecked (Archive.down8 49152 2) (Archive.up8 49152 2) (actual plan13 0 2320) stored2320 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan13 2110 2321 :=
  (Batch.join (Batch.join (Batch.join node2110 node2142) (Batch.join node2174 (Batch.join node2206 node2238))) (Batch.join (Batch.join node2270 node2286) (Batch.join node2302 (Batch.join node2318 node2320))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2321 : Batch plan13 2321 2337 := .node 2321 4 (held (actual plan13 4 2321))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2337 : Batch plan13 2337 2353 := .node 2337 4 (held (actual plan13 4 2337))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2353 : Batch plan13 2353 2369 := .node 2353 4 (held (actual plan13 4 2353))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2369 : Batch plan13 2369 2385 := .node 2369 4 (held (actual plan13 4 2369))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2385 : Batch plan13 2385 2393 := .node 2385 3 (held (actual plan13 3 2385))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2393 : Batch plan13 2393 2401 := .node 2393 3 (held (actual plan13 3 2393))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2401 : Batch plan13 2401 2409 := .node 2401 3 (held (actual plan13 3 2401))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2409 : Batch plan13 2409 2417 := .node 2409 3 (held (actual plan13 3 2409))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2417 : Batch plan13 2417 2425 := .node 2417 3 (held (actual plan13 3 2417))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2425 : Batch plan13 2425 2433 := .node 2425 3 (held (actual plan13 3 2425))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2433 : Batch plan13 2433 2441 := .node 2433 3 (held (actual plan13 3 2433))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2441 : Batch plan13 2441 2449 := .node 2441 3 (held (actual plan13 3 2441))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2449 : Batch plan13 2449 2457 := .node 2449 3 (held (actual plan13 3 2449))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2457 : Batch plan13 2457 2465 := .node 2457 3 (held (actual plan13 3 2457))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2465 : Batch plan13 2465 2473 := .node 2465 3 (held (actual plan13 3 2465))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2473 : Batch plan13 2473 2481 := .node 2473 3 (held (actual plan13 3 2473))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2481 : Batch plan13 2481 2485 := .node 2481 2 (held (actual plan13 2 2481))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2485 : Batch plan13 2485 2517 := .node 2485 5 (held (actual plan13 5 2485))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2517 : Batch plan13 2517 2525 := .node 2517 3 (held (actual plan13 3 2517))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2525 : Batch plan13 2525 2529 := .node 2525 2 (held (actual plan13 2 2525))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2529 : Batch plan13 2529 2531 := .node 2529 1 (held (actual plan13 1 2529))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2531 : Batch plan13 2531 2532 := .node 2531 0 (held (actual plan13 0 2531))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate11 : Batch plan13 2321 2532 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node2321 node2337) (Batch.join node2353 (Batch.join node2369 node2385))) (Batch.join (Batch.join node2393 (Batch.join node2401 node2409)) (Batch.join node2417 (Batch.join node2425 node2433)))) (Batch.join (Batch.join (Batch.join node2441 node2449) (Batch.join node2457 (Batch.join node2465 node2473))) (Batch.join (Batch.join node2481 (Batch.join node2485 node2517)) (Batch.join node2525 (Batch.join node2529 node2531)))))
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P13
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 211 0 plate0
  | 1 => panel 211 1 plate1
  | 2 => panel 211 2 plate2
  | 3 => panel 211 3 plate3
  | 4 => panel 211 4 plate4
  | 5 => panel 211 5 plate5
  | 6 => panel 211 6 plate6
  | 7 => panel 211 7 plate7
  | 8 => panel 211 8 plate8
  | 9 => panel 211 9 plate9
  | 10 => panel 211 10 plate10
  | 11 => panel 211 11 plate11
  | _ => fun _ => 0
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P13
def fee1 : Nat → Nat
  | 0 => 29
  | 1 => 94
  | 2 => 339
  | 3 => 1514
  | 4 => 6494
  | 5 => 27347
  | 6 => 115542
  | 7 => 489025
  | 8 => 2069105
  | 9 => 8753737
  | 10 => 37034828
  | 11 => 96595597
  | _ => 0
def key0 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 12 864256 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 12 864256 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 12 864256 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 12 864256 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 12 864256 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 12 864256 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 12 864256 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨1,12,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 12 864256 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨2,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 12 864256 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 12 864256 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨4,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 12 864256 (fee1 10) key10 (source 10 20))
def key11 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root11 := held (precode 12 864256 (fee1 11) key11 (source 11 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 12 864256 (root0.val-1)
  | 1,_ => key1.decode 12 864256 (root1.val-1)
  | 2,_ => key2.decode 12 864256 (root2.val-1)
  | 3,_ => key3.decode 12 864256 (root3.val-1)
  | 4,_ => key4.decode 12 864256 (root4.val-1)
  | 5,_ => key5.decode 12 864256 (root5.val-1)
  | 6,_ => key6.decode 12 864256 (root6.val-1)
  | 7,_ => key7.decode 12 864256 (root7.val-1)
  | 8,_ => key8.decode 12 864256 (root8.val-1)
  | 9,_ => key9.decode 12 864256 (root9.val-1)
  | 10,_ => key10.decode 12 864256 (root10.val-1)
  | 11,_ => key11.decode 12 864256 (root11.val-1)
  | _,_ => 0
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P13
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P13
def initialValues : Nat → Nat
  | 0 => 0x19ab8d00000000000000000003000000000000001ebf8f00000000000000000003000000000000000e8455000000000000000000020000000000000016c2000000000000000000000300000000000000130e4a00000000000000000002000000000000001520a8000000000000000000020000000000000017629200000000000000000003000000000000000855bb00000000000000000001000000000000001122e700000000000000000003000000000000000cba4a0000000000000000000200000000000000040e0700000000000000000001000000000000001d7f9500000000000000000004
  | 1 => 0x474f6c000000000000000000080000000000000047478600000000000000000008000000000000002fc35d00000000000000000006000000000000003092a400000000000000000007000000000000003d0f7f00000000000000000008000000000000003fd37d00000000000000000008000000000000003dec4a000000000000000000080000000000000040120500000000000000000008000000000000003994fc000000000000000000080000000000000031f19d00000000000000000007000000000000006523450000000000000000000c0000000000000037b16100000000000000000006
  | 2 => 0x106ddb50000000000000000001f00000000000000c522c10000000000000000001900000000000000d0b5cb0000000000000000001c00000000000000f1cf430000000000000000001e00000000000000f28ea50000000000000000001c00000000000000e99c890000000000000000001d00000000000000f577cd0000000000000000001d00000000000000dac4240000000000000000001c00000000000000f036c10000000000000000001e00000000000000c69b280000000000000000001a00000000000000e67f0f0000000000000000001b00000000000000dce6900000000000000000001c
  | 3 => 0x404be5d0000000000000000007e00000000000003ec737e0000000000000000007e000000000000042d939c00000000000000000082000000000000040b1ea10000000000000000007e00000000000003ebf7a80000000000000000007c00000000000003fd1f4c0000000000000000007d00000000000003fc63500000000000000000007c000000000000041a880b0000000000000000008100000000000003da0145000000000000000000790000000000000434aaa80000000000000000008500000000000003fc718e0000000000000000007d000000000000040a54fb0000000000000000007d
  | 4 => 0x1140be890000000000000000021d000000000000111b6dae0000000000000000021c000000000000111e19870000000000000000021b0000000000001112dc5500000000000000000219000000000000114ea0500000000000000000022100000000000011391ed80000000000000000021e000000000000113185b50000000000000000021e0000000000001100775a000000000000000002190000000000001118b8270000000000000000021e0000000000001161cc070000000000000000021d000000000000113055db0000000000000000021e00000000000011668b6c00000000000000000222
  | 5 => 0x483ee0d5000000000000000008e50000000000004844f385000000000000000008ea000000000000485898c2000000000000000008e70000000000004825509f000000000000000008e5000000000000485b5c16000000000000000008e8000000000000485c6905000000000000000008e6000000000000487bfd62000000000000000008ea00000000000048529a29000000000000000008ea000000000000486122cd000000000000000008e8000000000000480ab733000000000000000008e1000000000000486c1e2e000000000000000008e8000000000000486d025a000000000000000008e5
  | 6 => 0x131d7134c0000000000000000259e00000000000131f0bf7b000000000000000025a400000000000131671c760000000000000000259700000000000131827f680000000000000000259d0000000000013184637b0000000000000000259800000000000131e21831000000000000000025a100000000000131b7db6d0000000000000000259b0000000000013188abed0000000000000000259b00000000000131d7c3e5000000000000000025a200000000000131b70c04000000000000000025a0000000000001312b6a330000000000000000259100000000000131a786890000000000000000259e
  | 7 => 0x50d73484b00000000000000009f290000000000050ddcf7cb00000000000000009f310000000000050d91291500000000000000009f300000000000050daeebdc00000000000000009f350000000000050dc76e2600000000000000009f340000000000050db5583a00000000000000009f2b0000000000050d40289a00000000000000009f270000000000050dd75e5c00000000000000009f340000000000050dba4c2f00000000000000009f2b0000000000050dc2b87c00000000000000009f310000000000050e147c9a00000000000000009f430000000000050d92077600000000000000009f29
  | 8 => 0x15616a52230000000000000002a18c0000000000156171e0dc0000000000000002a18200000000001560e5273d0000000000000002a18300000000001561cd722a0000000000000002a18e000000000015617347a10000000000000002a18500000000001561c8b2f60000000000000002a19200000000001561444f1a0000000000000002a1890000000000156167154f0000000000000002a18600000000001561a5857b0000000000000002a18f000000000015616346b80000000000000002a184000000000015616d4fab0000000000000002a1800000000000156209315b0000000000000002a199
  | 9 => 0x5a74c9e156000000000000000b218d00000000005a7497451f000000000000000b218800000000005a74539b7b000000000000000b218d00000000005a74887073000000000000000b217f00000000005a74b1dc26000000000000000b218b00000000005a74960ec7000000000000000b217f00000000005a74630130000000000000000b218a00000000005a74ba3558000000000000000b218c00000000005a74bdc661000000000000000b218200000000005a73ee5711000000000000000b217f00000000005a747afcb0000000000000000b218700000000005a74e446bc000000000000000b2180
  | 10 => 0x17eb20bc203000000000000002f179c00000000017eb127a7d8000000000000002f179000000000017eb1982450000000000000002f179f00000000017eb1beb58b000000000000002f179b00000000017eb0fed9a8000000000000002f178b00000000017eb231671a000000000000002f17a600000000017eb2829f5f000000000000002f17ae00000000017eb1fd894a000000000000002f179b00000000017eb17ea12c000000000000002f179800000000017eb1ccc311000000000000002f17a700000000017eb18b4528000000000000002f179700000000017eb18c17a5000000000000002f1796
  | 11 => 0x2d58446f550000000000000007ad3dd0000000002d58451e6d9000000000000007ad3ef0000000002d58431659b000000000000007ad3e00000000002d583eb1af7000000000000007ad3dc0000000002d5843dd121000000000000007ad3ed0000000002d58446aa61000000000000007ad3d60000000002d583f5307d000000000000007ad3cd0000000002d5844fb712000000000000007ad3dd0000000002d584629a73000000000000007ad3e80000000002d584027ed4000000000000007ad3db0000000002d5841563cd000000000000007ad3e40000000002d584e3f0a7000000000000007ad3f1
  | _ => 0
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P13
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
theorem branchEq : load1 = branches (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 12 864256 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 12 864256 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 12 864256 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 12 864256 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 12 864256 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 12 864256 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 12 864256 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 12 864256 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 12 864256 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 12 864256 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 12 864256 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branch11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 11 20 = a11 := rfl
theorem saved11 : load1 11 20 = key11.decode 12 864256 (root11.val-1) :=
  (congrFun (congrFun branchEq 11) 20).trans (branch11 (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) (i : Nat) (hi : 12 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i 20 = 0 := by
  have : i = (i-12)+12 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 12 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 12 864256 (root0.val-1)) (key1.decode 12 864256 (root1.val-1)) (key2.decode 12 864256 (root2.val-1)) (key3.decode 12 864256 (root3.val-1)) (key4.decode 12 864256 (root4.val-1)) (key5.decode 12 864256 (root5.val-1)) (key6.decode 12 864256 (root6.val-1)) (key7.decode 12 864256 (root7.val-1)) (key8.decode 12 864256 (root8.val-1)) (key9.decode 12 864256 (root9.val-1)) (key10.decode 12 864256 (root10.val-1)) (key11.decode 12 864256 (root11.val-1)) i hi)
end Astra.P13
end
