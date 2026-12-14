import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows47
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P7
def plan7 : Spec := ⟨7,4,3943904,3,0x50406020301,[(15, 3), (16, 4), (17, 5), (6, 3), (7, 4), (8, 5), (9, 6), (10, 7), (11, 8), (12, 9), (13, 10), (14, 11)]⟩

end Astra.P7
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan7 0 32 := .node 0 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 0) stored0 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan7 32 64 := .node 32 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 32) stored32 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan7 64 96 := .node 64 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 64) stored64 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan7 96 128 := .node 96 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 96) stored96 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan7 128 160 := .node 128 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 128) stored128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored160 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node160 : Batch plan7 160 192 := .node 160 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 160) stored160 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan7 192 224 := .node 192 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 192) stored192 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored224 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 224))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node224 : Batch plan7 224 256 := .node 224 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 224) stored224 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored256 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 256))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node256 : Batch plan7 256 288 := .node 256 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 256) stored256 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored288 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 288))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node288 : Batch plan7 288 320 := .node 288 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 288) stored288 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored320 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 320))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node320 : Batch plan7 320 352 := .node 320 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 320) stored320 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored352 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 352))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node352 : Batch plan7 352 384 := .node 352 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 352) stored352 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored384 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 384))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node384 : Batch plan7 384 416 := .node 384 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 384) stored384 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored416 := held (ensure (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 416))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node416 : Batch plan7 416 432 := .node 416 4 (liftChecked (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 416) stored416 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored432 := held (ensure (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 432))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node432 : Batch plan7 432 440 := .node 432 3 (liftChecked (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 432) stored432 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored440 := held (ensure (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 440))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node440 : Batch plan7 440 441 := .node 440 0 (liftChecked (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 440) stored440 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan7 0 441 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node0 node32) (Batch.join node64 node96)) (Batch.join (Batch.join node128 node160) (Batch.join node192 node224))) (Batch.join (Batch.join (Batch.join node256 node288) (Batch.join node320 node352)) (Batch.join (Batch.join node384 node416) (Batch.join node432 node440))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored441 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 441))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node441 : Batch plan7 441 473 := .node 441 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 441) stored441 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored473 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 473))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node473 : Batch plan7 473 505 := .node 473 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 473) stored473 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored505 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 505))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node505 : Batch plan7 505 537 := .node 505 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 505) stored505 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored537 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 537))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node537 : Batch plan7 537 569 := .node 537 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 537) stored537 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored569 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 569))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node569 : Batch plan7 569 601 := .node 569 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 569) stored569 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored601 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 601))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node601 : Batch plan7 601 633 := .node 601 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 601) stored601 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored633 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 633))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node633 : Batch plan7 633 665 := .node 633 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 633) stored633 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored665 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 665))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node665 : Batch plan7 665 697 := .node 665 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 665) stored665 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored697 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 697))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node697 : Batch plan7 697 729 := .node 697 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 697) stored697 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored729 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 729))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node729 : Batch plan7 729 761 := .node 729 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 729) stored729 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored761 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 761))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node761 : Batch plan7 761 793 := .node 761 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 761) stored761 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored793 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 793))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node793 : Batch plan7 793 825 := .node 793 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 793) stored793 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored825 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 825))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node825 : Batch plan7 825 857 := .node 825 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 825) stored825 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored857 := held (ensure (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 857))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node857 : Batch plan7 857 873 := .node 857 4 (liftChecked (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 857) stored857 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored873 := held (ensure (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 873))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node873 : Batch plan7 873 881 := .node 873 3 (liftChecked (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 873) stored873 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored881 := held (ensure (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 881))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node881 : Batch plan7 881 882 := .node 881 0 (liftChecked (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 881) stored881 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan7 441 882 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node441 node473) (Batch.join node505 node537)) (Batch.join (Batch.join node569 node601) (Batch.join node633 node665))) (Batch.join (Batch.join (Batch.join node697 node729) (Batch.join node761 node793)) (Batch.join (Batch.join node825 node857) (Batch.join node873 node881))))
end Astra.P7
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored882 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 882))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node882 : Batch plan7 882 914 := .node 882 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 882) stored882 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored914 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 914))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node914 : Batch plan7 914 946 := .node 914 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 914) stored914 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored946 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 946))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node946 : Batch plan7 946 978 := .node 946 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 946) stored946 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored978 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 978))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node978 : Batch plan7 978 1010 := .node 978 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 978) stored978 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1010 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1010))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1010 : Batch plan7 1010 1042 := .node 1010 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1010) stored1010 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1042 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1042))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1042 : Batch plan7 1042 1074 := .node 1042 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1042) stored1042 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1074 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1074))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1074 : Batch plan7 1074 1106 := .node 1074 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1074) stored1074 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1106 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1106))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1106 : Batch plan7 1106 1138 := .node 1106 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1106) stored1106 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1138 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1138))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1138 : Batch plan7 1138 1170 := .node 1138 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1138) stored1138 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1170 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1170))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1170 : Batch plan7 1170 1202 := .node 1170 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1170) stored1170 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1202 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1202))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1202 : Batch plan7 1202 1234 := .node 1202 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1202) stored1202 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1234 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1234))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1234 : Batch plan7 1234 1266 := .node 1234 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1234) stored1234 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1266 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1266))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1266 : Batch plan7 1266 1298 := .node 1266 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1266) stored1266 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1298 := held (ensure (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 1298))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1298 : Batch plan7 1298 1314 := .node 1298 4 (liftChecked (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 1298) stored1298 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1314 := held (ensure (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 1314))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1314 : Batch plan7 1314 1322 := .node 1314 3 (liftChecked (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 1314) stored1314 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1322 := held (ensure (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 1322))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1322 : Batch plan7 1322 1323 := .node 1322 0 (liftChecked (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 1322) stored1322 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan7 882 1323 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node882 node914) (Batch.join node946 node978)) (Batch.join (Batch.join node1010 node1042) (Batch.join node1074 node1106))) (Batch.join (Batch.join (Batch.join node1138 node1170) (Batch.join node1202 node1234)) (Batch.join (Batch.join node1266 node1298) (Batch.join node1314 node1322))))
end Astra.P7
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1323 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1323))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1323 : Batch plan7 1323 1355 := .node 1323 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1323) stored1323 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1355 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1355))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1355 : Batch plan7 1355 1387 := .node 1355 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1355) stored1355 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1387 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1387))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1387 : Batch plan7 1387 1419 := .node 1387 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1387) stored1387 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1419 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1419))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1419 : Batch plan7 1419 1451 := .node 1419 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1419) stored1419 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1451 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1451))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1451 : Batch plan7 1451 1483 := .node 1451 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1451) stored1451 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1483 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1483))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1483 : Batch plan7 1483 1515 := .node 1483 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1483) stored1483 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1515 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1515))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1515 : Batch plan7 1515 1547 := .node 1515 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1515) stored1515 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1547 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1547))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1547 : Batch plan7 1547 1579 := .node 1547 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1547) stored1547 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1579 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1579))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1579 : Batch plan7 1579 1611 := .node 1579 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1579) stored1579 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1611 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1611))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1611 : Batch plan7 1611 1643 := .node 1611 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1611) stored1611 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1643 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1643))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1643 : Batch plan7 1643 1675 := .node 1643 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1643) stored1643 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1675 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1675))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1675 : Batch plan7 1675 1707 := .node 1675 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1675) stored1675 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1707 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1707))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1707 : Batch plan7 1707 1739 := .node 1707 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1707) stored1707 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1739 := held (ensure (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 1739))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1739 : Batch plan7 1739 1755 := .node 1739 4 (liftChecked (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 1739) stored1739 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1755 := held (ensure (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 1755))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1755 : Batch plan7 1755 1763 := .node 1755 3 (liftChecked (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 1755) stored1755 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1763 := held (ensure (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 1763))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1763 : Batch plan7 1763 1764 := .node 1763 0 (liftChecked (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 1763) stored1763 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan7 1323 1764 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node1323 node1355) (Batch.join node1387 node1419)) (Batch.join (Batch.join node1451 node1483) (Batch.join node1515 node1547))) (Batch.join (Batch.join (Batch.join node1579 node1611) (Batch.join node1643 node1675)) (Batch.join (Batch.join node1707 node1739) (Batch.join node1755 node1763))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1764 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1764))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1764 : Batch plan7 1764 1796 := .node 1764 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1764) stored1764 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1796 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1796))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1796 : Batch plan7 1796 1828 := .node 1796 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1796) stored1796 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1828 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1828))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1828 : Batch plan7 1828 1860 := .node 1828 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1828) stored1828 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1860 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1860))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1860 : Batch plan7 1860 1892 := .node 1860 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1860) stored1860 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1892 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1892))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1892 : Batch plan7 1892 1924 := .node 1892 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1892) stored1892 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1924 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1924))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1924 : Batch plan7 1924 1956 := .node 1924 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1924) stored1924 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1956 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1956))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1956 : Batch plan7 1956 1988 := .node 1956 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1956) stored1956 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1988 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1988))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1988 : Batch plan7 1988 2020 := .node 1988 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 1988) stored1988 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2020 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2020))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2020 : Batch plan7 2020 2052 := .node 2020 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2020) stored2020 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2052 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2052))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2052 : Batch plan7 2052 2084 := .node 2052 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2052) stored2052 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2084 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2084))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2084 : Batch plan7 2084 2116 := .node 2084 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2084) stored2084 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2116 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2116))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2116 : Batch plan7 2116 2148 := .node 2116 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2116) stored2116 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2148 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2148))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2148 : Batch plan7 2148 2180 := .node 2148 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2148) stored2148 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2180 := held (ensure (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 2180))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2180 : Batch plan7 2180 2196 := .node 2180 4 (liftChecked (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 2180) stored2180 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2196 := held (ensure (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 2196))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2196 : Batch plan7 2196 2204 := .node 2196 3 (liftChecked (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 2196) stored2196 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2204 := held (ensure (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 2204))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2204 : Batch plan7 2204 2205 := .node 2204 0 (liftChecked (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 2204) stored2204 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan7 1764 2205 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node1764 node1796) (Batch.join node1828 node1860)) (Batch.join (Batch.join node1892 node1924) (Batch.join node1956 node1988))) (Batch.join (Batch.join (Batch.join node2020 node2052) (Batch.join node2084 node2116)) (Batch.join (Batch.join node2148 node2180) (Batch.join node2196 node2204))))
end Astra.P7
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2205 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2205))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2205 : Batch plan7 2205 2237 := .node 2205 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2205) stored2205 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2237 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2237))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2237 : Batch plan7 2237 2269 := .node 2237 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2237) stored2237 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2269 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2269))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2269 : Batch plan7 2269 2301 := .node 2269 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2269) stored2269 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2301 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2301))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2301 : Batch plan7 2301 2333 := .node 2301 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2301) stored2301 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2333 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2333))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2333 : Batch plan7 2333 2365 := .node 2333 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2333) stored2333 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2365 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2365))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2365 : Batch plan7 2365 2397 := .node 2365 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2365) stored2365 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2397 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2397))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2397 : Batch plan7 2397 2429 := .node 2397 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2397) stored2397 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2429 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2429))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2429 : Batch plan7 2429 2461 := .node 2429 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2429) stored2429 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2461 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2461))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2461 : Batch plan7 2461 2493 := .node 2461 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2461) stored2461 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2493 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2493))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2493 : Batch plan7 2493 2525 := .node 2493 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2493) stored2493 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2525 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2525))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2525 : Batch plan7 2525 2557 := .node 2525 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2525) stored2525 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2557 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2557))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2557 : Batch plan7 2557 2589 := .node 2557 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2557) stored2557 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2589 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2589))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2589 : Batch plan7 2589 2621 := .node 2589 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2589) stored2589 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2621 := held (ensure (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 2621))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2621 : Batch plan7 2621 2637 := .node 2621 4 (liftChecked (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 2621) stored2621 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2637 := held (ensure (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 2637))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2637 : Batch plan7 2637 2645 := .node 2637 3 (liftChecked (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 2637) stored2637 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2645 := held (ensure (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 2645))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2645 : Batch plan7 2645 2646 := .node 2645 0 (liftChecked (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 2645) stored2645 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan7 2205 2646 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node2205 node2237) (Batch.join node2269 node2301)) (Batch.join (Batch.join node2333 node2365) (Batch.join node2397 node2429))) (Batch.join (Batch.join (Batch.join node2461 node2493) (Batch.join node2525 node2557)) (Batch.join (Batch.join node2589 node2621) (Batch.join node2637 node2645))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2646 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2646))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2646 : Batch plan7 2646 2678 := .node 2646 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2646) stored2646 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2678 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2678))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2678 : Batch plan7 2678 2710 := .node 2678 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2678) stored2678 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2710 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2710))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2710 : Batch plan7 2710 2742 := .node 2710 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2710) stored2710 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2742 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2742))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2742 : Batch plan7 2742 2774 := .node 2742 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2742) stored2742 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2774 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2774))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2774 : Batch plan7 2774 2806 := .node 2774 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2774) stored2774 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2806 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2806))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2806 : Batch plan7 2806 2838 := .node 2806 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2806) stored2806 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2838 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2838))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2838 : Batch plan7 2838 2870 := .node 2838 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2838) stored2838 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2870 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2870))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2870 : Batch plan7 2870 2902 := .node 2870 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2870) stored2870 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2902 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2902))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2902 : Batch plan7 2902 2934 := .node 2902 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2902) stored2902 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2934 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2934))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2934 : Batch plan7 2934 2966 := .node 2934 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2934) stored2934 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2966 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2966))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2966 : Batch plan7 2966 2998 := .node 2966 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2966) stored2966 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2998 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2998))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2998 : Batch plan7 2998 3030 := .node 2998 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 2998) stored2998 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3030 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 3030))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3030 : Batch plan7 3030 3062 := .node 3030 5 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan7 5 3030) stored3030 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3062 := held (ensure (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 3062))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3062 : Batch plan7 3062 3078 := .node 3062 4 (liftChecked (Archive.down8 393216 8) (Archive.up8 393216 8) (actual plan7 4 3062) stored3062 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3078 := held (ensure (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 3078))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3078 : Batch plan7 3078 3086 := .node 3078 3 (liftChecked (Archive.down8 196608 8) (Archive.up8 196608 8) (actual plan7 3 3078) stored3078 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3086 := held (ensure (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 3086))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3086 : Batch plan7 3086 3087 := .node 3086 0 (liftChecked (Archive.down8 24576 8) (Archive.up8 24576 8) (actual plan7 0 3086) stored3086 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan7 2646 3087 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node2646 node2678) (Batch.join node2710 node2742)) (Batch.join (Batch.join node2774 node2806) (Batch.join node2838 node2870))) (Batch.join (Batch.join (Batch.join node2902 node2934) (Batch.join node2966 node2998)) (Batch.join (Batch.join node3030 node3062) (Batch.join node3078 node3086))))
end Astra.P7
end
