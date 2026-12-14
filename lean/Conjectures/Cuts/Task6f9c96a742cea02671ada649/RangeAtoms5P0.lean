import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms11P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P5
def plan5 : Spec := ⟨5,2,7887808,3,0x3040201,[(15, 3), (16, 4), (17, 5), (6, 3), (7, 4), (8, 5), (9, 6), (10, 7), (11, 8), (12, 9), (13, 10), (14, 11)]⟩

end Astra.P5
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan5 0 32 := .node 0 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 0) stored0 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan5 32 64 := .node 32 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 32) stored32 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan5 64 96 := .node 64 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 64) stored64 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan5 96 128 := .node 96 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 96) stored96 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan5 128 160 := .node 128 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 128) stored128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored160 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node160 : Batch plan5 160 192 := .node 160 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 160) stored160 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan5 192 224 := .node 192 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 192) stored192 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored224 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 224))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node224 : Batch plan5 224 256 := .node 224 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 224) stored224 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored256 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 256))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node256 : Batch plan5 256 288 := .node 256 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 256) stored256 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored288 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 288))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node288 : Batch plan5 288 320 := .node 288 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 288) stored288 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored320 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 320))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node320 : Batch plan5 320 352 := .node 320 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 320) stored320 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored352 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 352))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node352 : Batch plan5 352 384 := .node 352 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 352) stored352 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored384 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 384))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node384 : Batch plan5 384 416 := .node 384 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 384) stored384 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored416 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 416))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node416 : Batch plan5 416 448 := .node 416 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 416) stored416 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored448 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 448))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node448 : Batch plan5 448 480 := .node 448 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 448) stored448 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored480 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 480))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node480 : Batch plan5 480 512 := .node 480 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 480) stored480 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored512 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 512))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node512 : Batch plan5 512 544 := .node 512 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 512) stored512 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored544 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 544))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node544 : Batch plan5 544 576 := .node 544 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 544) stored544 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored576 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 576))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node576 : Batch plan5 576 608 := .node 576 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 576) stored576 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored608 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 608))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node608 : Batch plan5 608 640 := .node 608 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 608) stored608 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored640 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 640))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node640 : Batch plan5 640 672 := .node 640 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 640) stored640 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored672 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 672))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node672 : Batch plan5 672 688 := .node 672 4 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 672) stored672 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored688 := held (ensure (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node688 : Batch plan5 688 692 := .node 688 2 (liftChecked (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 688) stored688 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored692 := held (ensure (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 692))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node692 : Batch plan5 692 694 := .node 692 1 (liftChecked (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 692) stored692 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan5 0 694 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node0 (Batch.join node32 node64)) (Batch.join node96 (Batch.join node128 node160))) (Batch.join (Batch.join node192 (Batch.join node224 node256)) (Batch.join node288 (Batch.join node320 node352)))) (Batch.join (Batch.join (Batch.join node384 (Batch.join node416 node448)) (Batch.join node480 (Batch.join node512 node544))) (Batch.join (Batch.join node576 (Batch.join node608 node640)) (Batch.join node672 (Batch.join node688 node692)))))
end Astra.P5
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored694 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 694))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node694 : Batch plan5 694 726 := .node 694 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 694) stored694 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored726 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 726))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node726 : Batch plan5 726 758 := .node 726 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 726) stored726 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored758 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 758))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node758 : Batch plan5 758 790 := .node 758 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 758) stored758 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored790 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 790))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node790 : Batch plan5 790 822 := .node 790 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 790) stored790 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored822 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 822))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node822 : Batch plan5 822 854 := .node 822 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 822) stored822 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored854 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 854))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node854 : Batch plan5 854 886 := .node 854 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 854) stored854 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored886 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 886))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node886 : Batch plan5 886 918 := .node 886 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 886) stored886 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored918 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 918))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node918 : Batch plan5 918 950 := .node 918 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 918) stored918 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored950 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 950))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node950 : Batch plan5 950 982 := .node 950 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 950) stored950 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored982 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 982))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node982 : Batch plan5 982 1014 := .node 982 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 982) stored982 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1014 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1014))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1014 : Batch plan5 1014 1046 := .node 1014 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1014) stored1014 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1046 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1046))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1046 : Batch plan5 1046 1078 := .node 1046 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1046) stored1046 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1078 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1078))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1078 : Batch plan5 1078 1110 := .node 1078 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1078) stored1078 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1110 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1110))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1110 : Batch plan5 1110 1142 := .node 1110 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1110) stored1110 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1142 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1142))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1142 : Batch plan5 1142 1174 := .node 1142 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1142) stored1142 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1174 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1174))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1174 : Batch plan5 1174 1206 := .node 1174 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1174) stored1174 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1206 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1206))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1206 : Batch plan5 1206 1238 := .node 1206 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1206) stored1206 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1238 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1238))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1238 : Batch plan5 1238 1270 := .node 1238 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1238) stored1238 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1270 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1270))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1270 : Batch plan5 1270 1302 := .node 1270 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1270) stored1270 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1302 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1302))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1302 : Batch plan5 1302 1334 := .node 1302 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1302) stored1302 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1334 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1334))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1334 : Batch plan5 1334 1366 := .node 1334 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1334) stored1334 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1366 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 1366))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1366 : Batch plan5 1366 1382 := .node 1366 4 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 1366) stored1366 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1382 := held (ensure (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 1382))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1382 : Batch plan5 1382 1386 := .node 1382 2 (liftChecked (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 1382) stored1382 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1386 := held (ensure (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 1386))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1386 : Batch plan5 1386 1388 := .node 1386 1 (liftChecked (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 1386) stored1386 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan5 694 1388 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node694 (Batch.join node726 node758)) (Batch.join node790 (Batch.join node822 node854))) (Batch.join (Batch.join node886 (Batch.join node918 node950)) (Batch.join node982 (Batch.join node1014 node1046)))) (Batch.join (Batch.join (Batch.join node1078 (Batch.join node1110 node1142)) (Batch.join node1174 (Batch.join node1206 node1238))) (Batch.join (Batch.join node1270 (Batch.join node1302 node1334)) (Batch.join node1366 (Batch.join node1382 node1386)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1388 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1388))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1388 : Batch plan5 1388 1420 := .node 1388 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1388) stored1388 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1420 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1420))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1420 : Batch plan5 1420 1452 := .node 1420 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1420) stored1420 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1452 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1452))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1452 : Batch plan5 1452 1484 := .node 1452 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1452) stored1452 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1484 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1484))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1484 : Batch plan5 1484 1516 := .node 1484 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1484) stored1484 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1516 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1516))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1516 : Batch plan5 1516 1548 := .node 1516 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1516) stored1516 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1548 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1548))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1548 : Batch plan5 1548 1580 := .node 1548 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1548) stored1548 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1580 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1580))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1580 : Batch plan5 1580 1612 := .node 1580 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1580) stored1580 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1612 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1612))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1612 : Batch plan5 1612 1644 := .node 1612 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1612) stored1612 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1644 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1644))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1644 : Batch plan5 1644 1676 := .node 1644 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1644) stored1644 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1676 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1676))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1676 : Batch plan5 1676 1708 := .node 1676 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1676) stored1676 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1708 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1708))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1708 : Batch plan5 1708 1740 := .node 1708 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1708) stored1708 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1740 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1740))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1740 : Batch plan5 1740 1772 := .node 1740 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1740) stored1740 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1772 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1772))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1772 : Batch plan5 1772 1804 := .node 1772 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1772) stored1772 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1804 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1804))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1804 : Batch plan5 1804 1836 := .node 1804 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1804) stored1804 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1836 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1836))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1836 : Batch plan5 1836 1868 := .node 1836 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1836) stored1836 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1868 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1868))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1868 : Batch plan5 1868 1900 := .node 1868 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1868) stored1868 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1900 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1900))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1900 : Batch plan5 1900 1932 := .node 1900 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1900) stored1900 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1932 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1932))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1932 : Batch plan5 1932 1964 := .node 1932 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1932) stored1932 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1964 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1964))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1964 : Batch plan5 1964 1996 := .node 1964 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1964) stored1964 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1996 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1996))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1996 : Batch plan5 1996 2028 := .node 1996 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 1996) stored1996 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2028 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2028))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2028 : Batch plan5 2028 2060 := .node 2028 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2028) stored2028 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2060 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 2060))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2060 : Batch plan5 2060 2076 := .node 2060 4 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 2060) stored2060 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2076 := held (ensure (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 2076))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2076 : Batch plan5 2076 2080 := .node 2076 2 (liftChecked (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 2076) stored2076 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2080 := held (ensure (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 2080))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2080 : Batch plan5 2080 2082 := .node 2080 1 (liftChecked (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 2080) stored2080 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan5 1388 2082 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node1388 (Batch.join node1420 node1452)) (Batch.join node1484 (Batch.join node1516 node1548))) (Batch.join (Batch.join node1580 (Batch.join node1612 node1644)) (Batch.join node1676 (Batch.join node1708 node1740)))) (Batch.join (Batch.join (Batch.join node1772 (Batch.join node1804 node1836)) (Batch.join node1868 (Batch.join node1900 node1932))) (Batch.join (Batch.join node1964 (Batch.join node1996 node2028)) (Batch.join node2060 (Batch.join node2076 node2080)))))
end Astra.P5
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2082 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2082))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2082 : Batch plan5 2082 2114 := .node 2082 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2082) stored2082 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2114 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2114))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2114 : Batch plan5 2114 2146 := .node 2114 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2114) stored2114 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2146 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2146))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2146 : Batch plan5 2146 2178 := .node 2146 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2146) stored2146 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2178 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2178))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2178 : Batch plan5 2178 2210 := .node 2178 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2178) stored2178 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2210 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2210))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2210 : Batch plan5 2210 2242 := .node 2210 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2210) stored2210 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2242 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2242))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2242 : Batch plan5 2242 2274 := .node 2242 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2242) stored2242 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2274 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2274))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2274 : Batch plan5 2274 2306 := .node 2274 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2274) stored2274 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2306 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2306))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2306 : Batch plan5 2306 2338 := .node 2306 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2306) stored2306 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2338 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2338))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2338 : Batch plan5 2338 2370 := .node 2338 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2338) stored2338 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2370 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2370))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2370 : Batch plan5 2370 2402 := .node 2370 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2370) stored2370 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2402 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2402))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2402 : Batch plan5 2402 2434 := .node 2402 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2402) stored2402 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2434 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2434))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2434 : Batch plan5 2434 2466 := .node 2434 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2434) stored2434 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2466 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2466))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2466 : Batch plan5 2466 2498 := .node 2466 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2466) stored2466 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2498 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2498))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2498 : Batch plan5 2498 2530 := .node 2498 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2498) stored2498 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2530 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2530))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2530 : Batch plan5 2530 2562 := .node 2530 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2530) stored2530 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2562 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2562))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2562 : Batch plan5 2562 2594 := .node 2562 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2562) stored2562 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2594 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2594))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2594 : Batch plan5 2594 2626 := .node 2594 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2594) stored2594 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2626 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2626))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2626 : Batch plan5 2626 2658 := .node 2626 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2626) stored2626 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2658 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2658))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2658 : Batch plan5 2658 2690 := .node 2658 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2658) stored2658 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2690 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2690))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2690 : Batch plan5 2690 2722 := .node 2690 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2690) stored2690 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2722 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2722))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2722 : Batch plan5 2722 2754 := .node 2722 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2722) stored2722 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2754 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 2754))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2754 : Batch plan5 2754 2770 := .node 2754 4 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 2754) stored2754 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2770 := held (ensure (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 2770))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2770 : Batch plan5 2770 2774 := .node 2770 2 (liftChecked (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 2770) stored2770 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2774 := held (ensure (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 2774))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2774 : Batch plan5 2774 2776 := .node 2774 1 (liftChecked (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 2774) stored2774 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan5 2082 2776 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node2082 (Batch.join node2114 node2146)) (Batch.join node2178 (Batch.join node2210 node2242))) (Batch.join (Batch.join node2274 (Batch.join node2306 node2338)) (Batch.join node2370 (Batch.join node2402 node2434)))) (Batch.join (Batch.join (Batch.join node2466 (Batch.join node2498 node2530)) (Batch.join node2562 (Batch.join node2594 node2626))) (Batch.join (Batch.join node2658 (Batch.join node2690 node2722)) (Batch.join node2754 (Batch.join node2770 node2774)))))
end Astra.P5
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P5
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2776 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2776))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2776 : Batch plan5 2776 2808 := .node 2776 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2776) stored2776 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2808 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2808))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2808 : Batch plan5 2808 2840 := .node 2808 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2808) stored2808 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2840 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2840))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2840 : Batch plan5 2840 2872 := .node 2840 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2840) stored2840 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2872 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2872))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2872 : Batch plan5 2872 2904 := .node 2872 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2872) stored2872 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2904 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2904))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2904 : Batch plan5 2904 2936 := .node 2904 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2904) stored2904 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2936 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2936))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2936 : Batch plan5 2936 2968 := .node 2936 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2936) stored2936 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2968 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2968))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2968 : Batch plan5 2968 3000 := .node 2968 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 2968) stored2968 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3000 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3000))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3000 : Batch plan5 3000 3032 := .node 3000 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3000) stored3000 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3032 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3032))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3032 : Batch plan5 3032 3064 := .node 3032 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3032) stored3032 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3064 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3064))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3064 : Batch plan5 3064 3096 := .node 3064 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3064) stored3064 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3096 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3096))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3096 : Batch plan5 3096 3128 := .node 3096 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3096) stored3096 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3128 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3128 : Batch plan5 3128 3160 := .node 3128 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3128) stored3128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3160 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3160 : Batch plan5 3160 3192 := .node 3160 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3160) stored3160 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3192 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3192 : Batch plan5 3192 3224 := .node 3192 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3192) stored3192 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3224 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3224))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3224 : Batch plan5 3224 3256 := .node 3224 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3224) stored3224 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3256 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3256))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3256 : Batch plan5 3256 3288 := .node 3256 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3256) stored3256 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3288 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3288))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3288 : Batch plan5 3288 3320 := .node 3288 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3288) stored3288 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3320 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3320))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3320 : Batch plan5 3320 3352 := .node 3320 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3320) stored3320 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3352 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3352))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3352 : Batch plan5 3352 3384 := .node 3352 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3352) stored3352 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3384 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3384))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3384 : Batch plan5 3384 3416 := .node 3384 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3384) stored3384 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3416 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3416))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3416 : Batch plan5 3416 3448 := .node 3416 5 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan5 5 3416) stored3416 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3448 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 3448))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3448 : Batch plan5 3448 3464 := .node 3448 4 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan5 4 3448) stored3448 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3464 := held (ensure (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 3464))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3464 : Batch plan5 3464 3468 := .node 3464 2 (liftChecked (Archive.down8 65536 8) (Archive.up8 65536 8) (actual plan5 2 3464) stored3464 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3468 := held (ensure (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 3468))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3468 : Batch plan5 3468 3470 := .node 3468 1 (liftChecked (Archive.down8 32768 8) (Archive.up8 32768 8) (actual plan5 1 3468) stored3468 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan5 2776 3470 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node2776 (Batch.join node2808 node2840)) (Batch.join node2872 (Batch.join node2904 node2936))) (Batch.join (Batch.join node2968 (Batch.join node3000 node3032)) (Batch.join node3064 (Batch.join node3096 node3128)))) (Batch.join (Batch.join (Batch.join node3160 (Batch.join node3192 node3224)) (Batch.join node3256 (Batch.join node3288 node3320))) (Batch.join (Batch.join node3352 (Batch.join node3384 node3416)) (Batch.join node3448 (Batch.join node3464 node3468)))))
end Astra.P5
end
