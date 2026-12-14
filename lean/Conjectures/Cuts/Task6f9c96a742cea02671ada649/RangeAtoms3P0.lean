import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms7P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P3
def plan3 : Spec := ⟨3,1,15775616,2,0x201,[(15, 3), (16, 4), (5, 3), (6, 4), (7, 5), (8, 6), (9, 7), (10, 8), (11, 9), (12, 10), (13, 11), (14, 12)]⟩

end Astra.P3
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan3 0 32 := .node 0 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 0) stored0 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan3 32 64 := .node 32 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 32) stored32 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan3 64 96 := .node 64 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 64) stored64 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan3 96 128 := .node 96 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 96) stored96 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan3 128 160 := .node 128 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 128) stored128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored160 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node160 : Batch plan3 160 192 := .node 160 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 160) stored160 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan3 192 224 := .node 192 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 192) stored192 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored224 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 224))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node224 : Batch plan3 224 256 := .node 224 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 224) stored224 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored256 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 256))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node256 : Batch plan3 256 288 := .node 256 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 256) stored256 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored288 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 288))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node288 : Batch plan3 288 320 := .node 288 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 288) stored288 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored320 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 320))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node320 : Batch plan3 320 352 := .node 320 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 320) stored320 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored352 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 352))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node352 : Batch plan3 352 384 := .node 352 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 352) stored352 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored384 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 384))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node384 : Batch plan3 384 416 := .node 384 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 384) stored384 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored416 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 416))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node416 : Batch plan3 416 448 := .node 416 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 416) stored416 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored448 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 448))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node448 : Batch plan3 448 480 := .node 448 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 448) stored448 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored480 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 480))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node480 : Batch plan3 480 512 := .node 480 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 480) stored480 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored512 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 512))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node512 : Batch plan3 512 544 := .node 512 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 512) stored512 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored544 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 544))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node544 : Batch plan3 544 576 := .node 544 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 544) stored544 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored576 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 576))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node576 : Batch plan3 576 608 := .node 576 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 576) stored576 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored608 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 608))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node608 : Batch plan3 608 640 := .node 608 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 608) stored608 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored640 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 640))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node640 : Batch plan3 640 672 := .node 640 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 640) stored640 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored672 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 672))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node672 : Batch plan3 672 704 := .node 672 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 672) stored672 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored704 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 704))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node704 : Batch plan3 704 736 := .node 704 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 704) stored704 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored736 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 736))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node736 : Batch plan3 736 768 := .node 736 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 736) stored736 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored768 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 768))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node768 : Batch plan3 768 800 := .node 768 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 768) stored768 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored800 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 800))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node800 : Batch plan3 800 832 := .node 800 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 800) stored800 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored832 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 832))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node832 : Batch plan3 832 864 := .node 832 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 832) stored832 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored864 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 864))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node864 : Batch plan3 864 896 := .node 864 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 864) stored864 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored896 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 896))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node896 : Batch plan3 896 928 := .node 896 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 896) stored896 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored928 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 928))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node928 : Batch plan3 928 960 := .node 928 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 928) stored928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored960 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 960))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node960 : Batch plan3 960 992 := .node 960 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 960) stored960 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored992 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 992))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node992 : Batch plan3 992 1024 := .node 992 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 992) stored992 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1024 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1024))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1024 : Batch plan3 1024 1056 := .node 1024 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1024) stored1024 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1056 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1056))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1056 : Batch plan3 1056 1088 := .node 1056 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1056) stored1056 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1088 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1088))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1088 : Batch plan3 1088 1120 := .node 1088 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1088) stored1088 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1120 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1120))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1120 : Batch plan3 1120 1152 := .node 1120 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1120) stored1120 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1152 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1152))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1152 : Batch plan3 1152 1184 := .node 1152 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1152) stored1152 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1184 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1184))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1184 : Batch plan3 1184 1216 := .node 1184 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1184) stored1184 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1216 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1216))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1216 : Batch plan3 1216 1248 := .node 1216 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1216) stored1216 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1248 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1248))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1248 : Batch plan3 1248 1280 := .node 1248 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1248) stored1248 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1280 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1280))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1280 : Batch plan3 1280 1312 := .node 1280 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1280) stored1280 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1312 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1312))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1312 : Batch plan3 1312 1344 := .node 1312 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1312) stored1312 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1344 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1344))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1344 : Batch plan3 1344 1376 := .node 1344 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1344) stored1344 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1376 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1376))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1376 : Batch plan3 1376 1408 := .node 1376 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1376) stored1376 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1408 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1408))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1408 : Batch plan3 1408 1440 := .node 1408 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1408) stored1408 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1440 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1440))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1440 : Batch plan3 1440 1472 := .node 1440 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1440) stored1440 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1472 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1472))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1472 : Batch plan3 1472 1504 := .node 1472 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1472) stored1472 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1504 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1504))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1504 : Batch plan3 1504 1536 := .node 1504 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1504) stored1504 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1536 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1536))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1536 : Batch plan3 1536 1568 := .node 1536 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1536) stored1536 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1568 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1568))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1568 : Batch plan3 1568 1600 := .node 1568 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1568) stored1568 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1600 := held (ensure (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 1600))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1600 : Batch plan3 1600 1616 := .node 1600 4 (liftChecked (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 1600) stored1600 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1616 := held (ensure (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 1616))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1616 : Batch plan3 1616 1618 := .node 1616 1 (liftChecked (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 1616) stored1616 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1618 := held (ensure (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 1618))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1618 : Batch plan3 1618 1619 := .node 1618 0 (liftChecked (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 1618) stored1618 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan3 0 1619 :=
  (Batch.join (Batch.join (Batch.join (Batch.join (Batch.join node0 (Batch.join node32 node64)) (Batch.join node96 (Batch.join node128 node160))) (Batch.join (Batch.join node192 (Batch.join node224 node256)) (Batch.join (Batch.join node288 node320) (Batch.join node352 node384)))) (Batch.join (Batch.join (Batch.join node416 (Batch.join node448 node480)) (Batch.join node512 (Batch.join node544 node576))) (Batch.join (Batch.join node608 (Batch.join node640 node672)) (Batch.join (Batch.join node704 node736) (Batch.join node768 node800))))) (Batch.join (Batch.join (Batch.join (Batch.join node832 (Batch.join node864 node896)) (Batch.join node928 (Batch.join node960 node992))) (Batch.join (Batch.join node1024 (Batch.join node1056 node1088)) (Batch.join (Batch.join node1120 node1152) (Batch.join node1184 node1216)))) (Batch.join (Batch.join (Batch.join node1248 (Batch.join node1280 node1312)) (Batch.join (Batch.join node1344 node1376) (Batch.join node1408 node1440))) (Batch.join (Batch.join node1472 (Batch.join node1504 node1536)) (Batch.join (Batch.join node1568 node1600) (Batch.join node1616 node1618))))))
end Astra.P3
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1619 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1619))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1619 : Batch plan3 1619 1651 := .node 1619 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1619) stored1619 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1651 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1651))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1651 : Batch plan3 1651 1683 := .node 1651 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1651) stored1651 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1683 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1683))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1683 : Batch plan3 1683 1715 := .node 1683 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1683) stored1683 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1715 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1715))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1715 : Batch plan3 1715 1747 := .node 1715 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1715) stored1715 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1747 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1747))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1747 : Batch plan3 1747 1779 := .node 1747 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1747) stored1747 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1779 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1779))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1779 : Batch plan3 1779 1811 := .node 1779 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1779) stored1779 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1811 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1811))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1811 : Batch plan3 1811 1843 := .node 1811 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1811) stored1811 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1843 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1843))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1843 : Batch plan3 1843 1875 := .node 1843 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1843) stored1843 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1875 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1875))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1875 : Batch plan3 1875 1907 := .node 1875 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1875) stored1875 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1907 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1907))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1907 : Batch plan3 1907 1939 := .node 1907 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1907) stored1907 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1939 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1939))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1939 : Batch plan3 1939 1971 := .node 1939 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1939) stored1939 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1971 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1971))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1971 : Batch plan3 1971 2003 := .node 1971 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 1971) stored1971 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2003 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2003))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2003 : Batch plan3 2003 2035 := .node 2003 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2003) stored2003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2035 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2035))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2035 : Batch plan3 2035 2067 := .node 2035 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2035) stored2035 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2067 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2067))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2067 : Batch plan3 2067 2099 := .node 2067 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2067) stored2067 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2099 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2099))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2099 : Batch plan3 2099 2131 := .node 2099 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2099) stored2099 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2131 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2131))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2131 : Batch plan3 2131 2163 := .node 2131 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2131) stored2131 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2163 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2163))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2163 : Batch plan3 2163 2195 := .node 2163 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2163) stored2163 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2195 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2195))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2195 : Batch plan3 2195 2227 := .node 2195 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2195) stored2195 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2227 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2227))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2227 : Batch plan3 2227 2259 := .node 2227 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2227) stored2227 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2259 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2259))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2259 : Batch plan3 2259 2291 := .node 2259 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2259) stored2259 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2291 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2291))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2291 : Batch plan3 2291 2323 := .node 2291 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2291) stored2291 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2323 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2323))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2323 : Batch plan3 2323 2355 := .node 2323 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2323) stored2323 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2355 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2355))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2355 : Batch plan3 2355 2387 := .node 2355 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2355) stored2355 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2387 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2387))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2387 : Batch plan3 2387 2419 := .node 2387 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2387) stored2387 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2419 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2419))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2419 : Batch plan3 2419 2451 := .node 2419 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2419) stored2419 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2451 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2451))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2451 : Batch plan3 2451 2483 := .node 2451 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2451) stored2451 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2483 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2483))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2483 : Batch plan3 2483 2515 := .node 2483 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2483) stored2483 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2515 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2515))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2515 : Batch plan3 2515 2547 := .node 2515 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2515) stored2515 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2547 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2547))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2547 : Batch plan3 2547 2579 := .node 2547 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2547) stored2547 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2579 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2579))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2579 : Batch plan3 2579 2611 := .node 2579 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2579) stored2579 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2611 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2611))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2611 : Batch plan3 2611 2643 := .node 2611 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2611) stored2611 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2643 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2643))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2643 : Batch plan3 2643 2675 := .node 2643 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2643) stored2643 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2675 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2675))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2675 : Batch plan3 2675 2707 := .node 2675 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2675) stored2675 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2707 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2707))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2707 : Batch plan3 2707 2739 := .node 2707 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2707) stored2707 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2739 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2739))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2739 : Batch plan3 2739 2771 := .node 2739 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2739) stored2739 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2771 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2771))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2771 : Batch plan3 2771 2803 := .node 2771 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2771) stored2771 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2803 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2803))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2803 : Batch plan3 2803 2835 := .node 2803 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2803) stored2803 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2835 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2835))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2835 : Batch plan3 2835 2867 := .node 2835 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2835) stored2835 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2867 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2867))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2867 : Batch plan3 2867 2899 := .node 2867 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2867) stored2867 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2899 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2899))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2899 : Batch plan3 2899 2931 := .node 2899 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2899) stored2899 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2931 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2931))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2931 : Batch plan3 2931 2963 := .node 2931 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2931) stored2931 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2963 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2963))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2963 : Batch plan3 2963 2995 := .node 2963 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2963) stored2963 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored2995 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2995))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node2995 : Batch plan3 2995 3027 := .node 2995 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 2995) stored2995 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3027 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3027))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3027 : Batch plan3 3027 3059 := .node 3027 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3027) stored3027 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3059 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3059))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3059 : Batch plan3 3059 3091 := .node 3059 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3059) stored3059 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3091 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3091))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3091 : Batch plan3 3091 3123 := .node 3091 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3091) stored3091 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3123 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3123))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3123 : Batch plan3 3123 3155 := .node 3123 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3123) stored3123 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3155 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3155))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3155 : Batch plan3 3155 3187 := .node 3155 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3155) stored3155 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3187 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3187))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3187 : Batch plan3 3187 3219 := .node 3187 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3187) stored3187 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3219 := held (ensure (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 3219))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3219 : Batch plan3 3219 3235 := .node 3219 4 (liftChecked (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 3219) stored3219 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3235 := held (ensure (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 3235))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3235 : Batch plan3 3235 3237 := .node 3235 1 (liftChecked (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 3235) stored3235 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3237 := held (ensure (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 3237))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3237 : Batch plan3 3237 3238 := .node 3237 0 (liftChecked (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 3237) stored3237 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan3 1619 3238 :=
  (Batch.join (Batch.join (Batch.join (Batch.join (Batch.join node1619 (Batch.join node1651 node1683)) (Batch.join node1715 (Batch.join node1747 node1779))) (Batch.join (Batch.join node1811 (Batch.join node1843 node1875)) (Batch.join (Batch.join node1907 node1939) (Batch.join node1971 node2003)))) (Batch.join (Batch.join (Batch.join node2035 (Batch.join node2067 node2099)) (Batch.join node2131 (Batch.join node2163 node2195))) (Batch.join (Batch.join node2227 (Batch.join node2259 node2291)) (Batch.join (Batch.join node2323 node2355) (Batch.join node2387 node2419))))) (Batch.join (Batch.join (Batch.join (Batch.join node2451 (Batch.join node2483 node2515)) (Batch.join node2547 (Batch.join node2579 node2611))) (Batch.join (Batch.join node2643 (Batch.join node2675 node2707)) (Batch.join (Batch.join node2739 node2771) (Batch.join node2803 node2835)))) (Batch.join (Batch.join (Batch.join node2867 (Batch.join node2899 node2931)) (Batch.join (Batch.join node2963 node2995) (Batch.join node3027 node3059))) (Batch.join (Batch.join node3091 (Batch.join node3123 node3155)) (Batch.join (Batch.join node3187 node3219) (Batch.join node3235 node3237))))))
end Astra.P3
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3238 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3238))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3238 : Batch plan3 3238 3270 := .node 3238 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3238) stored3238 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3270 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3270))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3270 : Batch plan3 3270 3302 := .node 3270 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3270) stored3270 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3302 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3302))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3302 : Batch plan3 3302 3334 := .node 3302 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3302) stored3302 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3334 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3334))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3334 : Batch plan3 3334 3366 := .node 3334 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3334) stored3334 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3366 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3366))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3366 : Batch plan3 3366 3398 := .node 3366 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3366) stored3366 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3398 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3398))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3398 : Batch plan3 3398 3430 := .node 3398 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3398) stored3398 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3430 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3430))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3430 : Batch plan3 3430 3462 := .node 3430 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3430) stored3430 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3462 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3462))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3462 : Batch plan3 3462 3494 := .node 3462 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3462) stored3462 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3494 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3494))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3494 : Batch plan3 3494 3526 := .node 3494 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3494) stored3494 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3526 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3526))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3526 : Batch plan3 3526 3558 := .node 3526 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3526) stored3526 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3558 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3558))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3558 : Batch plan3 3558 3590 := .node 3558 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3558) stored3558 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3590 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3590))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3590 : Batch plan3 3590 3622 := .node 3590 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3590) stored3590 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3622 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3622))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3622 : Batch plan3 3622 3654 := .node 3622 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3622) stored3622 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3654 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3654))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3654 : Batch plan3 3654 3686 := .node 3654 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3654) stored3654 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3686 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3686))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3686 : Batch plan3 3686 3718 := .node 3686 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3686) stored3686 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3718 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3718))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3718 : Batch plan3 3718 3750 := .node 3718 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3718) stored3718 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3750 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3750))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3750 : Batch plan3 3750 3782 := .node 3750 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3750) stored3750 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3782 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3782))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3782 : Batch plan3 3782 3814 := .node 3782 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3782) stored3782 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3814 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3814))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3814 : Batch plan3 3814 3846 := .node 3814 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3814) stored3814 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3846 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3846))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3846 : Batch plan3 3846 3878 := .node 3846 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3846) stored3846 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3878 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3878))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3878 : Batch plan3 3878 3910 := .node 3878 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3878) stored3878 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3910 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3910))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3910 : Batch plan3 3910 3942 := .node 3910 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3910) stored3910 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3942 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3942))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3942 : Batch plan3 3942 3974 := .node 3942 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3942) stored3942 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored3974 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3974))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node3974 : Batch plan3 3974 4006 := .node 3974 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 3974) stored3974 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4006 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4006))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4006 : Batch plan3 4006 4038 := .node 4006 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4006) stored4006 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4038 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4038))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4038 : Batch plan3 4038 4070 := .node 4038 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4038) stored4038 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4070 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4070))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4070 : Batch plan3 4070 4102 := .node 4070 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4070) stored4070 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4102 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4102))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4102 : Batch plan3 4102 4134 := .node 4102 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4102) stored4102 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4134 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4134))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4134 : Batch plan3 4134 4166 := .node 4134 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4134) stored4134 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4166 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4166))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4166 : Batch plan3 4166 4198 := .node 4166 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4166) stored4166 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4198 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4198))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4198 : Batch plan3 4198 4230 := .node 4198 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4198) stored4198 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4230 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4230))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4230 : Batch plan3 4230 4262 := .node 4230 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4230) stored4230 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4262 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4262))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4262 : Batch plan3 4262 4294 := .node 4262 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4262) stored4262 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4294 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4294))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4294 : Batch plan3 4294 4326 := .node 4294 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4294) stored4294 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4326 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4326))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4326 : Batch plan3 4326 4358 := .node 4326 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4326) stored4326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4358 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4358))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4358 : Batch plan3 4358 4390 := .node 4358 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4358) stored4358 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4390 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4390))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4390 : Batch plan3 4390 4422 := .node 4390 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4390) stored4390 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4422 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4422))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4422 : Batch plan3 4422 4454 := .node 4422 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4422) stored4422 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4454 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4454))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4454 : Batch plan3 4454 4486 := .node 4454 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4454) stored4454 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4486 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4486))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4486 : Batch plan3 4486 4518 := .node 4486 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4486) stored4486 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4518 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4518))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4518 : Batch plan3 4518 4550 := .node 4518 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4518) stored4518 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4550 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4550))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4550 : Batch plan3 4550 4582 := .node 4550 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4550) stored4550 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4582 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4582))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4582 : Batch plan3 4582 4614 := .node 4582 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4582) stored4582 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4614 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4614))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4614 : Batch plan3 4614 4646 := .node 4614 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4614) stored4614 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4646 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4646))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4646 : Batch plan3 4646 4678 := .node 4646 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4646) stored4646 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4678 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4678))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4678 : Batch plan3 4678 4710 := .node 4678 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4678) stored4678 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4710 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4710))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4710 : Batch plan3 4710 4742 := .node 4710 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4710) stored4710 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4742 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4742))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4742 : Batch plan3 4742 4774 := .node 4742 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4742) stored4742 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4774 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4774))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4774 : Batch plan3 4774 4806 := .node 4774 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4774) stored4774 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4806 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4806))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4806 : Batch plan3 4806 4838 := .node 4806 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4806) stored4806 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4838 := held (ensure (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 4838))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4838 : Batch plan3 4838 4854 := .node 4838 4 (liftChecked (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 4838) stored4838 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4854 := held (ensure (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 4854))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4854 : Batch plan3 4854 4856 := .node 4854 1 (liftChecked (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 4854) stored4854 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4856 := held (ensure (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 4856))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4856 : Batch plan3 4856 4857 := .node 4856 0 (liftChecked (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 4856) stored4856 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan3 3238 4857 :=
  (Batch.join (Batch.join (Batch.join (Batch.join (Batch.join node3238 (Batch.join node3270 node3302)) (Batch.join node3334 (Batch.join node3366 node3398))) (Batch.join (Batch.join node3430 (Batch.join node3462 node3494)) (Batch.join (Batch.join node3526 node3558) (Batch.join node3590 node3622)))) (Batch.join (Batch.join (Batch.join node3654 (Batch.join node3686 node3718)) (Batch.join node3750 (Batch.join node3782 node3814))) (Batch.join (Batch.join node3846 (Batch.join node3878 node3910)) (Batch.join (Batch.join node3942 node3974) (Batch.join node4006 node4038))))) (Batch.join (Batch.join (Batch.join (Batch.join node4070 (Batch.join node4102 node4134)) (Batch.join node4166 (Batch.join node4198 node4230))) (Batch.join (Batch.join node4262 (Batch.join node4294 node4326)) (Batch.join (Batch.join node4358 node4390) (Batch.join node4422 node4454)))) (Batch.join (Batch.join (Batch.join node4486 (Batch.join node4518 node4550)) (Batch.join (Batch.join node4582 node4614) (Batch.join node4646 node4678))) (Batch.join (Batch.join node4710 (Batch.join node4742 node4774)) (Batch.join (Batch.join node4806 node4838) (Batch.join node4854 node4856))))))
end Astra.P3
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P3
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4857 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4857))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4857 : Batch plan3 4857 4889 := .node 4857 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4857) stored4857 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4889 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4889))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4889 : Batch plan3 4889 4921 := .node 4889 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4889) stored4889 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4921 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4921))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4921 : Batch plan3 4921 4953 := .node 4921 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4921) stored4921 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4953 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4953))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4953 : Batch plan3 4953 4985 := .node 4953 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4953) stored4953 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored4985 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4985))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node4985 : Batch plan3 4985 5017 := .node 4985 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 4985) stored4985 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5017 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5017))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5017 : Batch plan3 5017 5049 := .node 5017 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5017) stored5017 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5049 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5049))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5049 : Batch plan3 5049 5081 := .node 5049 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5049) stored5049 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5081 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5081))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5081 : Batch plan3 5081 5113 := .node 5081 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5081) stored5081 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5113 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5113))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5113 : Batch plan3 5113 5145 := .node 5113 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5113) stored5113 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5145 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5145))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5145 : Batch plan3 5145 5177 := .node 5145 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5145) stored5145 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5177 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5177))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5177 : Batch plan3 5177 5209 := .node 5177 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5177) stored5177 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5209 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5209))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5209 : Batch plan3 5209 5241 := .node 5209 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5209) stored5209 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5241 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5241))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5241 : Batch plan3 5241 5273 := .node 5241 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5241) stored5241 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5273 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5273))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5273 : Batch plan3 5273 5305 := .node 5273 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5273) stored5273 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5305 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5305))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5305 : Batch plan3 5305 5337 := .node 5305 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5305) stored5305 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5337 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5337))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5337 : Batch plan3 5337 5369 := .node 5337 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5337) stored5337 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5369 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5369))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5369 : Batch plan3 5369 5401 := .node 5369 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5369) stored5369 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5401 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5401))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5401 : Batch plan3 5401 5433 := .node 5401 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5401) stored5401 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5433 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5433))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5433 : Batch plan3 5433 5465 := .node 5433 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5433) stored5433 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5465 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5465))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5465 : Batch plan3 5465 5497 := .node 5465 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5465) stored5465 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5497 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5497))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5497 : Batch plan3 5497 5529 := .node 5497 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5497) stored5497 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5529 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5529))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5529 : Batch plan3 5529 5561 := .node 5529 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5529) stored5529 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5561 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5561))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5561 : Batch plan3 5561 5593 := .node 5561 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5561) stored5561 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5593 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5593))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5593 : Batch plan3 5593 5625 := .node 5593 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5593) stored5593 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5625 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5625))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5625 : Batch plan3 5625 5657 := .node 5625 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5625) stored5625 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5657 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5657))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5657 : Batch plan3 5657 5689 := .node 5657 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5657) stored5657 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5689 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5689))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5689 : Batch plan3 5689 5721 := .node 5689 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5689) stored5689 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5721 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5721))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5721 : Batch plan3 5721 5753 := .node 5721 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5721) stored5721 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5753 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5753))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5753 : Batch plan3 5753 5785 := .node 5753 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5753) stored5753 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5785 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5785))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5785 : Batch plan3 5785 5817 := .node 5785 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5785) stored5785 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5817 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5817))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5817 : Batch plan3 5817 5849 := .node 5817 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5817) stored5817 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5849 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5849))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5849 : Batch plan3 5849 5881 := .node 5849 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5849) stored5849 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5881 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5881))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5881 : Batch plan3 5881 5913 := .node 5881 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5881) stored5881 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5913 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5913))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5913 : Batch plan3 5913 5945 := .node 5913 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5913) stored5913 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5945 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5945))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5945 : Batch plan3 5945 5977 := .node 5945 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5945) stored5945 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored5977 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5977))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node5977 : Batch plan3 5977 6009 := .node 5977 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 5977) stored5977 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6009 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6009))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6009 : Batch plan3 6009 6041 := .node 6009 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6009) stored6009 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6041 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6041))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6041 : Batch plan3 6041 6073 := .node 6041 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6041) stored6041 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6073 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6073))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6073 : Batch plan3 6073 6105 := .node 6073 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6073) stored6073 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6105 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6105))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6105 : Batch plan3 6105 6137 := .node 6105 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6105) stored6105 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6137 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6137))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6137 : Batch plan3 6137 6169 := .node 6137 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6137) stored6137 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6169 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6169))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6169 : Batch plan3 6169 6201 := .node 6169 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6169) stored6169 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6201 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6201))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6201 : Batch plan3 6201 6233 := .node 6201 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6201) stored6201 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6233 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6233))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6233 : Batch plan3 6233 6265 := .node 6233 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6233) stored6233 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6265 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6265))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6265 : Batch plan3 6265 6297 := .node 6265 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6265) stored6265 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6297 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6297))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6297 : Batch plan3 6297 6329 := .node 6297 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6297) stored6297 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6329 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6329))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6329 : Batch plan3 6329 6361 := .node 6329 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6329) stored6329 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6361 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6361))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6361 : Batch plan3 6361 6393 := .node 6361 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6361) stored6361 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6393 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6393))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6393 : Batch plan3 6393 6425 := .node 6393 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6393) stored6393 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6425 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6425))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6425 : Batch plan3 6425 6457 := .node 6425 5 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan3 5 6425) stored6425 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6457 := held (ensure (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 6457))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6457 : Batch plan3 6457 6473 := .node 6457 4 (liftChecked (Archive.down8 131072 8) (Archive.up8 131072 8) (actual plan3 4 6457) stored6457 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6473 := held (ensure (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 6473))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6473 : Batch plan3 6473 6475 := .node 6473 1 (liftChecked (Archive.down8 16384 8) (Archive.up8 16384 8) (actual plan3 1 6473) stored6473 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored6475 := held (ensure (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 6475))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node6475 : Batch plan3 6475 6476 := .node 6475 0 (liftChecked (Archive.down8 8192 8) (Archive.up8 8192 8) (actual plan3 0 6475) stored6475 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan3 4857 6476 :=
  (Batch.join (Batch.join (Batch.join (Batch.join (Batch.join node4857 (Batch.join node4889 node4921)) (Batch.join node4953 (Batch.join node4985 node5017))) (Batch.join (Batch.join node5049 (Batch.join node5081 node5113)) (Batch.join (Batch.join node5145 node5177) (Batch.join node5209 node5241)))) (Batch.join (Batch.join (Batch.join node5273 (Batch.join node5305 node5337)) (Batch.join node5369 (Batch.join node5401 node5433))) (Batch.join (Batch.join node5465 (Batch.join node5497 node5529)) (Batch.join (Batch.join node5561 node5593) (Batch.join node5625 node5657))))) (Batch.join (Batch.join (Batch.join (Batch.join node5689 (Batch.join node5721 node5753)) (Batch.join node5785 (Batch.join node5817 node5849))) (Batch.join (Batch.join node5881 (Batch.join node5913 node5945)) (Batch.join (Batch.join node5977 node6009) (Batch.join node6041 node6073)))) (Batch.join (Batch.join (Batch.join node6105 (Batch.join node6137 node6169)) (Batch.join (Batch.join node6201 node6233) (Batch.join node6265 node6297))) (Batch.join (Batch.join node6329 (Batch.join node6361 node6393)) (Batch.join (Batch.join node6425 node6457) (Batch.join node6473 node6475))))))
end Astra.P3
end
