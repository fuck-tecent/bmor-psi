import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P23
def plan23 : Spec := ⟨23,16,985976,5,0xe0c07060f03130d151216090b10110814040a020501,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (13, 10), (14, 11), (13, 12), (14, 13)]⟩

end Astra.P23
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan23 0 16 := .node 0 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 0) stored0 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan23 16 32 := .node 16 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 16) stored16 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan23 32 48 := .node 32 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 32) stored32 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan23 48 64 := .node 48 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 48) stored48 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan23 64 80 := .node 64 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 64) stored64 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored80 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 80))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node80 : Batch plan23 80 96 := .node 80 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 80) stored80 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan23 96 112 := .node 96 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 96) stored96 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan23 0 112 :=
  (Batch.join (Batch.join node0 (Batch.join node16 node32)) (Batch.join (Batch.join node48 node64) (Batch.join node80 node96)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored112 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 112))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node112 : Batch plan23 112 128 := .node 112 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 112) stored112 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan23 128 144 := .node 128 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 128) stored128 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored144 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 144))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node144 : Batch plan23 144 160 := .node 144 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 144) stored144 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored160 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node160 : Batch plan23 160 176 := .node 160 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 160) stored160 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored176 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 176))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node176 : Batch plan23 176 192 := .node 176 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 176) stored176 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan23 192 208 := .node 192 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 192) stored192 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored208 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 208))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node208 : Batch plan23 208 224 := .node 208 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 208) stored208 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan23 112 224 :=
  (Batch.join (Batch.join node112 (Batch.join node128 node144)) (Batch.join (Batch.join node160 node176) (Batch.join node192 node208)))
end Astra.P23
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored224 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 224))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node224 : Batch plan23 224 240 := .node 224 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 224) stored224 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored240 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 240))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node240 : Batch plan23 240 256 := .node 240 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 240) stored240 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored256 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 256))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node256 : Batch plan23 256 272 := .node 256 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 256) stored256 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored272 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 272))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node272 : Batch plan23 272 288 := .node 272 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 272) stored272 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored288 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 288))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node288 : Batch plan23 288 304 := .node 288 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 288) stored288 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored304 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 304))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node304 : Batch plan23 304 320 := .node 304 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 304) stored304 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored320 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 320))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node320 : Batch plan23 320 336 := .node 320 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 320) stored320 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan23 224 336 :=
  (Batch.join (Batch.join node224 (Batch.join node240 node256)) (Batch.join (Batch.join node272 node288) (Batch.join node304 node320)))
end Astra.P23
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored336 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 336))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node336 : Batch plan23 336 352 := .node 336 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 336) stored336 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored352 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 352))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node352 : Batch plan23 352 368 := .node 352 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 352) stored352 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored368 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 368))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node368 : Batch plan23 368 384 := .node 368 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 368) stored368 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored384 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 384))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node384 : Batch plan23 384 400 := .node 384 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 384) stored384 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored400 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 400))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node400 : Batch plan23 400 416 := .node 400 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 400) stored400 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored416 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 416))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node416 : Batch plan23 416 432 := .node 416 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 416) stored416 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored432 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 432))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node432 : Batch plan23 432 448 := .node 432 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 432) stored432 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan23 336 448 :=
  (Batch.join (Batch.join node336 (Batch.join node352 node368)) (Batch.join (Batch.join node384 node400) (Batch.join node416 node432)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored448 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 448))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node448 : Batch plan23 448 464 := .node 448 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 448) stored448 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored464 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 464))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node464 : Batch plan23 464 480 := .node 464 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 464) stored464 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored480 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 480))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node480 : Batch plan23 480 496 := .node 480 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 480) stored480 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored496 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 496))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node496 : Batch plan23 496 512 := .node 496 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 496) stored496 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored512 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 512))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node512 : Batch plan23 512 528 := .node 512 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 512) stored512 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored528 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 528))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node528 : Batch plan23 528 544 := .node 528 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 528) stored528 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored544 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 544))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node544 : Batch plan23 544 560 := .node 544 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 544) stored544 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan23 448 560 :=
  (Batch.join (Batch.join node448 (Batch.join node464 node480)) (Batch.join (Batch.join node496 node512) (Batch.join node528 node544)))
end Astra.P23
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored560 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 560))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node560 : Batch plan23 560 576 := .node 560 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 560) stored560 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored576 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 576))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node576 : Batch plan23 576 592 := .node 576 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 576) stored576 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored592 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 592))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node592 : Batch plan23 592 608 := .node 592 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 592) stored592 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored608 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 608))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node608 : Batch plan23 608 624 := .node 608 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 608) stored608 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored624 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 624))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node624 : Batch plan23 624 640 := .node 624 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 624) stored624 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored640 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 640))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node640 : Batch plan23 640 656 := .node 640 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 640) stored640 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored656 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 656))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node656 : Batch plan23 656 672 := .node 656 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 656) stored656 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan23 560 672 :=
  (Batch.join (Batch.join node560 (Batch.join node576 node592)) (Batch.join (Batch.join node608 node624) (Batch.join node640 node656)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored672 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 672))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node672 : Batch plan23 672 688 := .node 672 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 672) stored672 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored688 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node688 : Batch plan23 688 704 := .node 688 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 688) stored688 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored704 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 704))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node704 : Batch plan23 704 720 := .node 704 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 704) stored704 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored720 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 720))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node720 : Batch plan23 720 736 := .node 720 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 720) stored720 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored736 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 736))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node736 : Batch plan23 736 752 := .node 736 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 736) stored736 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored752 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 752))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node752 : Batch plan23 752 768 := .node 752 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 752) stored752 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored768 := held (ensure (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 768))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node768 : Batch plan23 768 784 := .node 768 4 (liftChecked (Archive.down8 1441792 8) (Archive.up8 1441792 8) (actual plan23 4 768) stored768 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan23 672 784 :=
  (Batch.join (Batch.join node672 (Batch.join node688 node704)) (Batch.join (Batch.join node720 node736) (Batch.join node752 node768)))
end Astra.P23
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored784 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 784))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node784 : Batch plan23 784 800 := .node 784 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 784) stored784 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored800 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 800))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node800 : Batch plan23 800 816 := .node 800 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 800) stored800 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored816 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 816))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node816 : Batch plan23 816 832 := .node 816 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 816) stored816 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored832 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 832))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node832 : Batch plan23 832 848 := .node 832 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 832) stored832 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored848 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 848))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node848 : Batch plan23 848 864 := .node 848 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 848) stored848 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored864 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 864))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node864 : Batch plan23 864 880 := .node 864 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 864) stored864 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored880 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 880))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node880 : Batch plan23 880 896 := .node 880 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 880) stored880 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan23 784 896 :=
  (Batch.join (Batch.join node784 (Batch.join node800 node816)) (Batch.join (Batch.join node832 node848) (Batch.join node864 node880)))
end Astra.P23
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored896 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 896))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node896 : Batch plan23 896 912 := .node 896 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 896) stored896 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored912 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 912))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node912 : Batch plan23 912 928 := .node 912 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 912) stored912 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored928 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 928))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node928 : Batch plan23 928 944 := .node 928 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 928) stored928 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored944 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 944))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node944 : Batch plan23 944 960 := .node 944 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 944) stored944 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored960 := held (ensure (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 960))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node960 : Batch plan23 960 976 := .node 960 4 (liftChecked (Archive.down8 1441792 2) (Archive.up8 1441792 2) (actual plan23 4 960) stored960 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored976 := held (ensure (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 976))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node976 : Batch plan23 976 984 := .node 976 3 (liftChecked (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 976) stored976 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored984 := held (ensure (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 984))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node984 : Batch plan23 984 992 := .node 984 3 (liftChecked (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 984) stored984 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored992 := held (ensure (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 992))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node992 : Batch plan23 992 1000 := .node 992 3 (liftChecked (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 992) stored992 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1000 := held (ensure (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 1000))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1000 : Batch plan23 1000 1008 := .node 1000 3 (liftChecked (Archive.down8 720896 2) (Archive.up8 720896 2) (actual plan23 3 1000) stored1000 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan23 896 1008 :=
  (Batch.join (Batch.join (Batch.join node896 node912) (Batch.join node928 node944)) (Batch.join (Batch.join node960 node976) (Batch.join node984 (Batch.join node992 node1000))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1008 : Batch plan23 1008 1016 := .node 1008 3 (held (actual plan23 3 1008))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1016 : Batch plan23 1016 1024 := .node 1016 3 (held (actual plan23 3 1016))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1024 : Batch plan23 1024 1032 := .node 1024 3 (held (actual plan23 3 1024))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1032 : Batch plan23 1032 1036 := .node 1032 2 (held (actual plan23 2 1032))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1036 : Batch plan23 1036 1040 := .node 1036 2 (held (actual plan23 2 1036))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1040 : Batch plan23 1040 1044 := .node 1040 2 (held (actual plan23 2 1040))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1044 : Batch plan23 1044 1048 := .node 1044 2 (held (actual plan23 2 1044))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1048 : Batch plan23 1048 1052 := .node 1048 2 (held (actual plan23 2 1048))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1052 : Batch plan23 1052 1056 := .node 1052 2 (held (actual plan23 2 1052))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1056 : Batch plan23 1056 1060 := .node 1056 2 (held (actual plan23 2 1056))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1060 : Batch plan23 1060 1064 := .node 1060 2 (held (actual plan23 2 1060))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1064 : Batch plan23 1064 1068 := .node 1064 2 (held (actual plan23 2 1064))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1068 : Batch plan23 1068 1072 := .node 1068 2 (held (actual plan23 2 1068))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1072 : Batch plan23 1072 1076 := .node 1072 2 (held (actual plan23 2 1072))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1076 : Batch plan23 1076 1078 := .node 1076 1 (held (actual plan23 1 1076))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1078 : Batch plan23 1078 1080 := .node 1078 1 (held (actual plan23 1 1078))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1080 : Batch plan23 1080 1082 := .node 1080 1 (held (actual plan23 1 1080))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1082 : Batch plan23 1082 1084 := .node 1082 1 (held (actual plan23 1 1082))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1084 : Batch plan23 1084 1086 := .node 1084 1 (held (actual plan23 1 1084))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1086 : Batch plan23 1086 1102 := .node 1086 4 (held (actual plan23 4 1086))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1102 : Batch plan23 1102 1118 := .node 1102 4 (held (actual plan23 4 1102))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1118 : Batch plan23 1118 1120 := .node 1118 1 (held (actual plan23 1 1118))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan23 1008 1120 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node1008 node1016) (Batch.join node1024 (Batch.join node1032 node1036))) (Batch.join (Batch.join node1040 (Batch.join node1044 node1048)) (Batch.join node1052 (Batch.join node1056 node1060)))) (Batch.join (Batch.join (Batch.join node1064 node1068) (Batch.join node1072 (Batch.join node1076 node1078))) (Batch.join (Batch.join node1080 (Batch.join node1082 node1084)) (Batch.join node1086 (Batch.join node1102 node1118)))))
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P23
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 112 0 plate0
  | 1 => panel 112 1 plate1
  | 2 => panel 112 2 plate2
  | 3 => panel 112 3 plate3
  | 4 => panel 112 4 plate4
  | 5 => panel 112 5 plate5
  | 6 => panel 112 6 plate6
  | 7 => panel 112 7 plate7
  | 8 => panel 112 8 plate8
  | 9 => panel 112 9 plate9
  | _ => fun _ => 0
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P23
def fee1 : Nat → Nat
  | 0 => 40
  | 1 => 171
  | 2 => 954
  | 3 => 5677
  | 4 => 32564
  | 5 => 187135
  | 6 => 1077276
  | 7 => 6199302
  | 8 => 35674126
  | 9 => 101916406
  | _ => 0
def key0 : Codec := ⟨1,11,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 22 458752 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,11,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 22 458752 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,11,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 22 458752 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,11,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 22 458752 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,11,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 22 458752 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,11,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 22 458752 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,11,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 22 458752 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 22 458752 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨4,5,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 22 458752 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨6,3,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 22 458752 (fee1 9) key9 (source 9 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 22 458752 (root0.val-1)
  | 1,_ => key1.decode 22 458752 (root1.val-1)
  | 2,_ => key2.decode 22 458752 (root2.val-1)
  | 3,_ => key3.decode 22 458752 (root3.val-1)
  | 4,_ => key4.decode 22 458752 (root4.val-1)
  | 5,_ => key5.decode 22 458752 (root5.val-1)
  | 6,_ => key6.decode 22 458752 (root6.val-1)
  | 7,_ => key7.decode 22 458752 (root7.val-1)
  | 8,_ => key8.decode 22 458752 (root8.val-1)
  | 9,_ => key9.decode 22 458752 (root9.val-1)
  | _,_ => 0
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P23
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P23
def initialValues : Nat → Nat
  | 0 => 0x2a16c000000000000000000010000000000000009e67a000000000000000000020000000000000006ccf70000000000000000000200000000000000056d5b00000000000000000001000000000000000b2c72000000000000000000030000000000000006c2650000000000000000000100000000000000052e2000000000000000000001000000000000000c60ae000000000000000000030000000000000005a382000000000000000000020000000000000005b46a00000000000000000001000000000000000b5340000000000000000000020000000000000010485e00000000000000000003000000000000000f5c0600000000000000000003000000000000000b0a34000000000000000000020000000000000003b878000000000000000000010000000000000000000000000000000000000000000000000000000f505d0000000000000000000400000000000000087acb0000000000000000000200000000000000026ed8000000000000000000010000000000000007560b00000000000000000002000000000000000341090000000000000000000100000000000000050c8300000000000000000002
  | 1 => 0x23210a000000000000000000080000000000000021cd6a00000000000000000008000000000000001ad155000000000000000000070000000000000023158400000000000000000008000000000000001d45a8000000000000000000080000000000000028cf390000000000000000000900000000000000296f64000000000000000000090000000000000017f6df000000000000000000040000000000000021a7be00000000000000000008000000000000001bdc49000000000000000000080000000000000015731400000000000000000005000000000000001f4f75000000000000000000070000000000000019639f0000000000000000000600000000000000254fdb000000000000000000080000000000000024dc0e00000000000000000009000000000000001c85bf0000000000000000000700000000000000205aa10000000000000000000700000000000000214ab2000000000000000000080000000000000032f3c00000000000000000000b000000000000001c190a000000000000000000070000000000000023bf9300000000000000000009000000000000002e234a0000000000000000000a
  | 2 => 0xc2c7a70000000000000000002b00000000000000d2e5e10000000000000000002c00000000000000be7b8d0000000000000000002b00000000000000c9d8e90000000000000000002c00000000000000c7a2dd0000000000000000002c00000000000000b238090000000000000000002800000000000000cd9f740000000000000000002d00000000000000beaabe0000000000000000002c00000000000000cc46310000000000000000002d00000000000000c37a330000000000000000002c00000000000000c76ebb0000000000000000002d00000000000000becbc90000000000000000002b00000000000000bb8f780000000000000000002b00000000000000c2741b0000000000000000002d00000000000000bb23530000000000000000002a00000000000000ce446b0000000000000000002d00000000000000b9d2790000000000000000002a00000000000000a085a30000000000000000002600000000000000c5e74e0000000000000000002b00000000000000c797810000000000000000002c00000000000000cabda70000000000000000002b00000000000000c9c6000000000000000000002d
  | 3 => 0x47c240000000000000000000103000000000000047f732a0000000000000000010200000000000004818452000000000000000001010000000000000483bfdf00000000000000000102000000000000048a3e8600000000000000000103000000000000049a05f500000000000000000106000000000000046f0b25000000000000000000ff000000000000047d2b8400000000000000000102000000000000048d8b110000000000000000010200000000000004770978000000000000000001010000000000000486f4330000000000000000010200000000000004788ac7000000000000000001010000000000000476d477000000000000000000ff000000000000049fde730000000000000000010500000000000004813f5e00000000000000000103000000000000045fa3fe000000000000000000fd0000000000000493bb6100000000000000000106000000000000049eb6b10000000000000000010a000000000000049be599000000000000000001050000000000000481e2f50000000000000000010200000000000004774bb8000000000000000000fe000000000000046de688000000000000000000fc
  | 4 => 0x19c3c25b000000000000000005c300000000000019e7c2f2000000000000000005cc00000000000019ce5c5e000000000000000005c700000000000019efe383000000000000000005cb00000000000019d68ee3000000000000000005c800000000000019ebdc86000000000000000005c900000000000019f0dda3000000000000000005cb00000000000019d1291c000000000000000005c700000000000019cd0545000000000000000005c700000000000019bc100e000000000000000005c500000000000019c7a68f000000000000000005c600000000000019d7e049000000000000000005cc00000000000019f694fe000000000000000005ce00000000000019b1bc81000000000000000005c100000000000019b72903000000000000000005c300000000000019e82f81000000000000000005ce00000000000019d1e94d000000000000000005c600000000000019d05dfa000000000000000005c400000000000019e7a232000000000000000005c600000000000019beda2f000000000000000005c500000000000019dab942000000000000000005cc00000000000019ff0f07000000000000000005d1
  | 5 => 0x94b0cd6800000000000000002140000000000000946b5c0f000000000000000021320000000000009479e3fb0000000000000000213700000000000094a91b420000000000000000213900000000000094b218ef0000000000000000213b000000000000949751170000000000000000213800000000000094ac95340000000000000000213d000000000000949434bc000000000000000021380000000000009483c74c0000000000000000213800000000000094aa076e0000000000000000214100000000000094b4f2f60000000000000000213e00000000000094adeb4e0000000000000000213c000000000000948392560000000000000000213300000000000094cc4dbb00000000000000002146000000000000947708cc0000000000000000213a000000000000949017ae0000000000000000213800000000000094ab69ee0000000000000000213b000000000000947b537d00000000000000002138000000000000948a5caa0000000000000000213800000000000094a89f460000000000000000213e00000000000094a1ee060000000000000000213b000000000000948a4a7a00000000000000002133
  | 6 => 0x35786f6af0000000000000000bf4a000000000003579d15630000000000000000bf50000000000003577870830000000000000000bf4b0000000000035785a8f90000000000000000bf4a000000000003575b2f9a0000000000000000bf410000000000035781e7b60000000000000000bf48000000000003573acd3c0000000000000000bf3c000000000003577aac2c0000000000000000bf4a0000000000035774cdba0000000000000000bf4a00000000000357a3cfab0000000000000000bf4b0000000000035772c9130000000000000000bf460000000000035782f0230000000000000000bf450000000000035786e3790000000000000000bf4d0000000000035788f39f0000000000000000bf45000000000003576ad0f20000000000000000bf4800000000000357723bd90000000000000000bf47000000000003577af48a0000000000000000bf4800000000000357557a680000000000000000bf4500000000000357827af30000000000000000bf4b0000000000035759dfe00000000000000000bf410000000000035773bfee0000000000000000bf430000000000035739f6800000000000000000bf41
  | 7 => 0x133aad58d400000000000000044cb60000000000133abb0d2c00000000000000044cb90000000000133ab39ca600000000000000044cb70000000000133ae8ddae00000000000000044cbd0000000000133ab3c65e00000000000000044cbf0000000000133ac9e02500000000000000044cba0000000000133a8844bb00000000000000044cbb0000000000133af0ef9400000000000000044cc20000000000133afe258a00000000000000044cc50000000000133ab9edca00000000000000044cb40000000000133ac92e2900000000000000044cbd0000000000133aaf260000000000000000044cb70000000000133abdddd400000000000000044cb70000000000133abc613200000000000000044cb70000000000133a9ddffa00000000000000044cbc0000000000133aa1ae5b00000000000000044cb80000000000133a870e8a00000000000000044cb00000000000133ae587f800000000000000044cc50000000000133a9aa1e900000000000000044cb50000000000133a85f61600000000000000044cb80000000000133ab0f05100000000000000044cbd0000000000133ab1b70400000000000000044cbf
  | 8 => 0x6ea7fa42250000000000000018be2d00000000006ea7d1e08e0000000000000018be2600000000006ea81387ae0000000000000018be3500000000006ea7ea2a380000000000000018be2100000000006ea82c34b10000000000000018be3300000000006ea7fe63d30000000000000018be2e00000000006ea8275f940000000000000018be3900000000006ea8089e110000000000000018be2400000000006ea7d473660000000000000018be2000000000006ea7e5fdca0000000000000018be2900000000006ea84b749e0000000000000018be3500000000006ea825cd730000000000000018be3400000000006ea80260f80000000000000018be2d00000000006ea822ec110000000000000018be3200000000006ea81e67de0000000000000018be3400000000006ea84e81070000000000000018be3b00000000006ea7f6f69f0000000000000018be3400000000006ea81946e00000000000000018be2b00000000006ea7f288100000000000000018be3100000000006ea7d860860000000000000018be2d00000000006ea81f52d00000000000000018be3100000000006ea84626ce0000000000000018be39
  | 9 => 0xcd26e6f2760000000000000046affc0000000000cd26c5c4100000000000000046affa0000000000cd269ea3e10000000000000046afe90000000000cd26caf83f0000000000000046aff80000000000cd269d17720000000000000046afe50000000000cd269ea88c0000000000000046afec0000000000cd26d410f20000000000000046aff60000000000cd271b23730000000000000046b0040000000000cd26c600140000000000000046aff60000000000cd26ccb42b0000000000000046affc0000000000cd26c173470000000000000046afe90000000000cd26af3f610000000000000046afeb0000000000cd26d674130000000000000046aff80000000000cd2699248e0000000000000046afe50000000000cd26d850fe0000000000000046aff40000000000cd26e45f010000000000000046aff20000000000cd26ef99890000000000000046affd0000000000cd26a6b3e80000000000000046afeb0000000000cd26e6bcfb0000000000000046affd0000000000cd26c2f0450000000000000046aff90000000000cd26eb8a1d0000000000000046affa0000000000cd26eda1e40000000000000046aff3
  | _ => 0
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P23
def branches (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : Nat → Nat → Nat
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
  | _,_ => 0
theorem branchEq : load1 = branches (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 22 458752 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 22 458752 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 22 458752 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 22 458752 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 22 458752 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 22 458752 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 22 458752 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 22 458752 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 22 458752 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 22 458752 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) (i : Nat) (hi : 10 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 i 20 = 0 := by
  have : i = (i-10)+10 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 10 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 22 458752 (root0.val-1)) (key1.decode 22 458752 (root1.val-1)) (key2.decode 22 458752 (root2.val-1)) (key3.decode 22 458752 (root3.val-1)) (key4.decode 22 458752 (root4.val-1)) (key5.decode 22 458752 (root5.val-1)) (key6.decode 22 458752 (root6.val-1)) (key7.decode 22 458752 (root7.val-1)) (key8.decode 22 458752 (root8.val-1)) (key9.decode 22 458752 (root9.val-1)) i hi)
end Astra.P23
end
