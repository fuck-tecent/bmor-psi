import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows37
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P29
def plan29 : Spec := ⟨29,19,830295,5,0xf160b140a0511171a0d15191b1c0e07120913180c06031008040201,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (13, 10), (14, 11), (13, 12), (14, 13)]⟩

end Astra.P29
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan29 0 16 := .node 0 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 0) stored0 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan29 16 32 := .node 16 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 16) stored16 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan29 32 48 := .node 32 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 32) stored32 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan29 48 64 := .node 48 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 48) stored48 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan29 64 80 := .node 64 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 64) stored64 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored80 := held (ensure (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 80))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node80 : Batch plan29 80 88 := .node 80 3 (liftChecked (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 80) stored80 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan29 0 88 :=
  (Batch.join (Batch.join node0 (Batch.join node16 node32)) (Batch.join node48 (Batch.join node64 node80)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored88 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 88))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node88 : Batch plan29 88 104 := .node 88 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 88) stored88 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored104 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 104))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node104 : Batch plan29 104 120 := .node 104 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 104) stored104 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored120 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 120))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node120 : Batch plan29 120 136 := .node 120 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 120) stored120 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored136 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 136))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node136 : Batch plan29 136 152 := .node 136 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 136) stored136 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored152 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 152))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node152 : Batch plan29 152 168 := .node 152 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 152) stored152 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored168 := held (ensure (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 168))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node168 : Batch plan29 168 176 := .node 168 3 (liftChecked (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 168) stored168 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan29 88 176 :=
  (Batch.join (Batch.join node88 (Batch.join node104 node120)) (Batch.join node136 (Batch.join node152 node168)))
end Astra.P29
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored176 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 176))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node176 : Batch plan29 176 192 := .node 176 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 176) stored176 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan29 192 208 := .node 192 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 192) stored192 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored208 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 208))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node208 : Batch plan29 208 224 := .node 208 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 208) stored208 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored224 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 224))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node224 : Batch plan29 224 240 := .node 224 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 224) stored224 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored240 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 240))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node240 : Batch plan29 240 256 := .node 240 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 240) stored240 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored256 := held (ensure (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 256))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node256 : Batch plan29 256 264 := .node 256 3 (liftChecked (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 256) stored256 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan29 176 264 :=
  (Batch.join (Batch.join node176 (Batch.join node192 node208)) (Batch.join node224 (Batch.join node240 node256)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored264 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 264))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node264 : Batch plan29 264 280 := .node 264 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 264) stored264 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored280 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 280))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node280 : Batch plan29 280 296 := .node 280 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 280) stored280 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored296 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 296))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node296 : Batch plan29 296 312 := .node 296 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 296) stored296 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored312 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 312))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node312 : Batch plan29 312 328 := .node 312 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 312) stored312 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored328 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 328))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node328 : Batch plan29 328 344 := .node 328 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 328) stored328 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored344 := held (ensure (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 344))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node344 : Batch plan29 344 352 := .node 344 3 (liftChecked (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 344) stored344 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan29 264 352 :=
  (Batch.join (Batch.join node264 (Batch.join node280 node296)) (Batch.join node312 (Batch.join node328 node344)))
end Astra.P29
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored352 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 352))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node352 : Batch plan29 352 368 := .node 352 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 352) stored352 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored368 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 368))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node368 : Batch plan29 368 384 := .node 368 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 368) stored368 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored384 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 384))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node384 : Batch plan29 384 400 := .node 384 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 384) stored384 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored400 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 400))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node400 : Batch plan29 400 416 := .node 400 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 400) stored400 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored416 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 416))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node416 : Batch plan29 416 432 := .node 416 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 416) stored416 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored432 := held (ensure (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 432))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node432 : Batch plan29 432 440 := .node 432 3 (liftChecked (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 432) stored432 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan29 352 440 :=
  (Batch.join (Batch.join node352 (Batch.join node368 node384)) (Batch.join node400 (Batch.join node416 node432)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored440 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 440))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node440 : Batch plan29 440 456 := .node 440 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 440) stored440 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored456 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 456))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node456 : Batch plan29 456 472 := .node 456 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 456) stored456 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored472 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 472))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node472 : Batch plan29 472 488 := .node 472 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 472) stored472 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored488 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 488))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node488 : Batch plan29 488 504 := .node 488 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 488) stored488 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored504 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 504))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node504 : Batch plan29 504 520 := .node 504 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 504) stored504 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored520 := held (ensure (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 520))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node520 : Batch plan29 520 528 := .node 520 3 (liftChecked (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 520) stored520 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan29 440 528 :=
  (Batch.join (Batch.join node440 (Batch.join node456 node472)) (Batch.join node488 (Batch.join node504 node520)))
end Astra.P29
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored528 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 528))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node528 : Batch plan29 528 544 := .node 528 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 528) stored528 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored544 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 544))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node544 : Batch plan29 544 560 := .node 544 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 544) stored544 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored560 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 560))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node560 : Batch plan29 560 576 := .node 560 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 560) stored560 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored576 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 576))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node576 : Batch plan29 576 592 := .node 576 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 576) stored576 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored592 := held (ensure (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 592))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node592 : Batch plan29 592 608 := .node 592 4 (liftChecked (Archive.down8 1835008 8) (Archive.up8 1835008 8) (actual plan29 4 592) stored592 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored608 := held (ensure (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 608))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node608 : Batch plan29 608 616 := .node 608 3 (liftChecked (Archive.down8 917504 8) (Archive.up8 917504 8) (actual plan29 3 608) stored608 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan29 528 616 :=
  (Batch.join (Batch.join node528 (Batch.join node544 node560)) (Batch.join node576 (Batch.join node592 node608)))
end Astra.P29
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored616 := held (ensure (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 616))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node616 : Batch plan29 616 632 := .node 616 4 (liftChecked (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 616) stored616 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored632 := held (ensure (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 632))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node632 : Batch plan29 632 648 := .node 632 4 (liftChecked (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 632) stored632 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored648 := held (ensure (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 648))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node648 : Batch plan29 648 664 := .node 648 4 (liftChecked (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 648) stored648 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored664 := held (ensure (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 664))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node664 : Batch plan29 664 680 := .node 664 4 (liftChecked (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 664) stored664 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored680 := held (ensure (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 680))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node680 : Batch plan29 680 696 := .node 680 4 (liftChecked (Archive.down8 1835008 4) (Archive.up8 1835008 4) (actual plan29 4 680) stored680 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored696 := held (ensure (Archive.down8 917504 4) (Archive.up8 917504 4) (actual plan29 3 696))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node696 : Batch plan29 696 704 := .node 696 3 (liftChecked (Archive.down8 917504 4) (Archive.up8 917504 4) (actual plan29 3 696) stored696 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan29 616 704 :=
  (Batch.join (Batch.join node616 (Batch.join node632 node648)) (Batch.join node664 (Batch.join node680 node696)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored704 := held (ensure (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 704))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node704 : Batch plan29 704 720 := .node 704 4 (liftChecked (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 704) stored704 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored720 := held (ensure (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 720))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node720 : Batch plan29 720 736 := .node 720 4 (liftChecked (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 720) stored720 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored736 := held (ensure (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 736))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node736 : Batch plan29 736 752 := .node 736 4 (liftChecked (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 736) stored736 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored752 := held (ensure (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 752))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node752 : Batch plan29 752 768 := .node 752 4 (liftChecked (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 752) stored752 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored768 := held (ensure (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 768))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node768 : Batch plan29 768 784 := .node 768 4 (liftChecked (Archive.down8 1835008 2) (Archive.up8 1835008 2) (actual plan29 4 768) stored768 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored784 := held (ensure (Archive.down8 917504 2) (Archive.up8 917504 2) (actual plan29 3 784))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node784 : Batch plan29 784 792 := .node 784 3 (liftChecked (Archive.down8 917504 2) (Archive.up8 917504 2) (actual plan29 3 784) stored784 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan29 704 792 :=
  (Batch.join (Batch.join node704 (Batch.join node720 node736)) (Batch.join node752 (Batch.join node768 node784)))
end Astra.P29
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node792 : Batch plan29 792 808 := .node 792 4 (held (actual plan29 4 792))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node808 : Batch plan29 808 824 := .node 808 4 (held (actual plan29 4 808))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node824 : Batch plan29 824 832 := .node 824 3 (held (actual plan29 3 824))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node832 : Batch plan29 832 840 := .node 832 3 (held (actual plan29 3 832))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node840 : Batch plan29 840 848 := .node 840 3 (held (actual plan29 3 840))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node848 : Batch plan29 848 856 := .node 848 3 (held (actual plan29 3 848))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node856 : Batch plan29 856 860 := .node 856 2 (held (actual plan29 2 856))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node860 : Batch plan29 860 864 := .node 860 2 (held (actual plan29 2 860))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node864 : Batch plan29 864 868 := .node 864 2 (held (actual plan29 2 864))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node868 : Batch plan29 868 872 := .node 868 2 (held (actual plan29 2 868))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node872 : Batch plan29 872 876 := .node 872 2 (held (actual plan29 2 872))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node876 : Batch plan29 876 880 := .node 876 2 (held (actual plan29 2 876))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan29 792 880 :=
  (Batch.join (Batch.join (Batch.join node792 (Batch.join node808 node824)) (Batch.join node832 (Batch.join node840 node848))) (Batch.join (Batch.join node856 (Batch.join node860 node864)) (Batch.join node868 (Batch.join node872 node876))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node880 : Batch plan29 880 884 := .node 880 2 (held (actual plan29 2 880))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node884 : Batch plan29 884 888 := .node 884 2 (held (actual plan29 2 884))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node888 : Batch plan29 888 892 := .node 888 2 (held (actual plan29 2 888))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node892 : Batch plan29 892 896 := .node 892 2 (held (actual plan29 2 892))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node896 : Batch plan29 896 898 := .node 896 1 (held (actual plan29 1 896))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node898 : Batch plan29 898 900 := .node 898 1 (held (actual plan29 1 898))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node900 : Batch plan29 900 902 := .node 900 1 (held (actual plan29 1 900))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node902 : Batch plan29 902 904 := .node 902 1 (held (actual plan29 1 902))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node904 : Batch plan29 904 906 := .node 904 1 (held (actual plan29 1 904))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node906 : Batch plan29 906 908 := .node 906 1 (held (actual plan29 1 906))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node908 : Batch plan29 908 910 := .node 908 1 (held (actual plan29 1 908))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node910 : Batch plan29 910 912 := .node 910 1 (held (actual plan29 1 910))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node912 : Batch plan29 912 914 := .node 912 1 (held (actual plan29 1 912))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node914 : Batch plan29 914 916 := .node 914 1 (held (actual plan29 1 914))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node916 : Batch plan29 916 932 := .node 916 4 (held (actual plan29 4 916))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node932 : Batch plan29 932 948 := .node 932 4 (held (actual plan29 4 932))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node948 : Batch plan29 948 964 := .node 948 4 (held (actual plan29 4 948))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node964 : Batch plan29 964 968 := .node 964 2 (held (actual plan29 2 964))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan29 880 968 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node880 node884) (Batch.join node888 node892)) (Batch.join (Batch.join node896 node898) (Batch.join node900 (Batch.join node902 node904)))) (Batch.join (Batch.join (Batch.join node906 node908) (Batch.join node910 node912)) (Batch.join (Batch.join node914 node916) (Batch.join node932 (Batch.join node948 node964)))))
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P29
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 88 0 plate0
  | 1 => panel 88 1 plate1
  | 2 => panel 88 2 plate2
  | 3 => panel 88 3 plate3
  | 4 => panel 88 4 plate4
  | 5 => panel 88 5 plate5
  | 6 => panel 88 6 plate6
  | 7 => panel 88 7 plate7
  | 8 => panel 88 8 plate8
  | 9 => panel 88 9 plate9
  | 10 => panel 88 10 plate10
  | _ => fun _ => 0
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P29
def fee1 : Nat → Nat
  | 0 => 34
  | 1 => 141
  | 2 => 642
  | 3 => 3452
  | 4 => 17677
  | 5 => 90225
  | 6 => 461851
  | 7 => 2364232
  | 8 => 12100429
  | 9 => 61932868
  | 10 => 68122100
  | _ => 0
def key0 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 28 360448 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 28 360448 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 28 360448 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 28 360448 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 28 360448 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 28 360448 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 28 360448 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨2,10,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 28 360448 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 28 360448 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 28 360448 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 28 360448 (fee1 10) key10 (source 10 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 28 360448 (root0.val-1)
  | 1,_ => key1.decode 28 360448 (root1.val-1)
  | 2,_ => key2.decode 28 360448 (root2.val-1)
  | 3,_ => key3.decode 28 360448 (root3.val-1)
  | 4,_ => key4.decode 28 360448 (root4.val-1)
  | 5,_ => key5.decode 28 360448 (root5.val-1)
  | 6,_ => key6.decode 28 360448 (root6.val-1)
  | 7,_ => key7.decode 28 360448 (root7.val-1)
  | 8,_ => key8.decode 28 360448 (root8.val-1)
  | 9,_ => key9.decode 28 360448 (root9.val-1)
  | 10,_ => key10.decode 28 360448 (root10.val-1)
  | _,_ => 0
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P29
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P29
def initialValues : Nat → Nat
  | 0 => 0x58902000000000000000000020000000000000007b411000000000000000000020000000000000003a5e1000000000000000000010000000000000003121d000000000000000000010000000000000002bd81000000000000000000010000000000000004cdd300000000000000000001000000000000000505c7000000000000000000010000000000000009142f0000000000000000000200000000000000034129000000000000000000010000000000000001b06f000000000000000000010000000000000005f3bd00000000000000000002000000000000000760410000000000000000000200000000000000000000000000000000000000000000000000000004b06c000000000000000000010000000000000002e059000000000000000000020000000000000004d767000000000000000000010000000000000004c9c80000000000000000000200000000000000017e6e0000000000000000000100000000000000050ec2000000000000000000010000000000000000b44e0000000000000000000100000000000000045cbd0000000000000000000100000000000000043b230000000000000000000100000000000000012d88000000000000000000010000000000000002f1420000000000000000000100000000000000055ba60000000000000000000100000000000000042fa4000000000000000000010000000000000002734800000000000000000001000000000000000110c800000000000000000001
  | 1 => 0x169cd800000000000000000006000000000000000b756e00000000000000000004000000000000000fda180000000000000000000400000000000000154c9c00000000000000000007000000000000000fbd460000000000000000000500000000000000136f0300000000000000000005000000000000000f94ed000000000000000000040000000000000010aed20000000000000000000500000000000000136e72000000000000000000060000000000000013059c00000000000000000005000000000000000dbb82000000000000000000040000000000000011e3f6000000000000000000060000000000000013476400000000000000000006000000000000000b55b6000000000000000000040000000000000015323a00000000000000000005000000000000001721c1000000000000000000060000000000000017ebac00000000000000000006000000000000000d409c00000000000000000004000000000000001704ef0000000000000000000700000000000000109e1900000000000000000005000000000000000fce2d000000000000000000050000000000000010af6c00000000000000000005000000000000000d58f800000000000000000005000000000000001131cc00000000000000000005000000000000000f53dd00000000000000000005000000000000000f3b1100000000000000000004000000000000000674b200000000000000000003000000000000000ef0d300000000000000000005
  | 2 => 0x50c69f00000000000000000017000000000000004d08f7000000000000000000170000000000000048ec3a00000000000000000016000000000000004d7f0f00000000000000000017000000000000004b258f00000000000000000017000000000000006226a60000000000000000001b0000000000000057c5a900000000000000000018000000000000004e56a0000000000000000000150000000000000053122800000000000000000016000000000000004e218700000000000000000017000000000000004cf3c5000000000000000000160000000000000055b27900000000000000000017000000000000005b91400000000000000000001b0000000000000051700000000000000000000016000000000000004b9d96000000000000000000160000000000000048eca90000000000000000001500000000000000529f5900000000000000000017000000000000005c63200000000000000000001800000000000000557b24000000000000000000170000000000000055bc86000000000000000000170000000000000049684700000000000000000017000000000000004aefab000000000000000000150000000000000047ea0c00000000000000000017000000000000004bfd2600000000000000000016000000000000004c035500000000000000000016000000000000004aa443000000000000000000170000000000000053f73b00000000000000000019000000000000004c41d600000000000000000016
  | 3 => 0x1a56c860000000000000000007600000000000001adcf480000000000000000007e00000000000001aa647c0000000000000000007b00000000000001b2e2750000000000000000007c00000000000001bab3510000000000000000007c00000000000001a0b7770000000000000000007a00000000000001ae92810000000000000000007900000000000001a0130f0000000000000000007a00000000000001aca7a10000000000000000007b00000000000001afc00e0000000000000000007d00000000000001bbacfd0000000000000000007e000000000000019d56bd0000000000000000007700000000000001a975680000000000000000007900000000000001a44e9e0000000000000000007b00000000000001b62fe40000000000000000007f00000000000001a46a1e0000000000000000007900000000000001a7cfb60000000000000000007c00000000000001a532f70000000000000000007900000000000001b2fbb40000000000000000007b000000000000019ee52c0000000000000000007600000000000001b911880000000000000000007f00000000000001aa7ece0000000000000000007c00000000000001ae5f450000000000000000007d00000000000001a175230000000000000000007a00000000000001ba796d0000000000000000008000000000000001b6d57f0000000000000000007e00000000000001b21d6f0000000000000000007b00000000000001acab5f0000000000000000007e
  | 4 => 0x88c1d7700000000000000000278000000000000089701770000000000000000027b0000000000000872b30300000000000000000271000000000000088b59eb00000000000000000278000000000000088570dd00000000000000000275000000000000088c13260000000000000000027800000000000008907f550000000000000000027a00000000000008a285740000000000000000027e0000000000000867d3e70000000000000000026f0000000000000893af050000000000000000027800000000000008913599000000000000000002790000000000000888007200000000000000000276000000000000089118ff00000000000000000279000000000000088f5bef0000000000000000027700000000000008a32e950000000000000000027c0000000000000873db1900000000000000000272000000000000087cb961000000000000000002780000000000000882d86200000000000000000276000000000000089620c70000000000000000027b00000000000008913a91000000000000000002790000000000000883d5ed00000000000000000275000000000000088774010000000000000000027600000000000008a5f2610000000000000000027b000000000000087a7380000000000000000002770000000000000884720b0000000000000000027100000000000008a2c1ef0000000000000000027b0000000000000889b70600000000000000000277000000000000088104ba00000000000000000276
  | 5 => 0x2b9aab9600000000000000000c920000000000002bca832400000000000000000c9d0000000000002b9551b600000000000000000c950000000000002bb6c58700000000000000000c9e0000000000002bb121b300000000000000000c940000000000002bb3a3f900000000000000000c9a0000000000002ba0483e00000000000000000c930000000000002b8cf45500000000000000000c900000000000002bc2d99c00000000000000000ca30000000000002b97a7aa00000000000000000c900000000000002b9351b300000000000000000c940000000000002b9848b300000000000000000c960000000000002ba9baaf00000000000000000c980000000000002b8e0b6500000000000000000c8f0000000000002bbbc08b00000000000000000c990000000000002ba1c2e300000000000000000c990000000000002b9c31ca00000000000000000c980000000000002b874b1d00000000000000000c900000000000002ba9710400000000000000000c970000000000002ba4d24c00000000000000000c980000000000002b9500ee00000000000000000c930000000000002ba53fff00000000000000000c970000000000002bad00e700000000000000000c950000000000002bc443aa00000000000000000ca00000000000002b9b7b8400000000000000000c930000000000002b9624f600000000000000000c930000000000002b828f5900000000000000000c8e0000000000002bab285200000000000000000c9e
  | 6 => 0xdf6fb45e00000000000000004070000000000000df601b2200000000000000004067000000000000df6540ec00000000000000004071000000000000df70f7090000000000000000406c000000000000df6560200000000000000000406f000000000000df73d5f70000000000000000406e000000000000df4a6e290000000000000000406c000000000000df38eed600000000000000004068000000000000df6a17e20000000000000000406d000000000000df433ed000000000000000004068000000000000df6e036400000000000000004074000000000000df835f4f00000000000000004073000000000000df5940e40000000000000000406f000000000000df71ea0300000000000000004070000000000000df6b2a1d0000000000000000406b000000000000df67269b0000000000000000406f000000000000df59f3590000000000000000406f000000000000df6aa23900000000000000004072000000000000df80b63d00000000000000004074000000000000df434cfb00000000000000004066000000000000df7e1fb400000000000000004076000000000000df73fdf200000000000000004074000000000000df7640a40000000000000000406b000000000000df87ea0f00000000000000004070000000000000df6ed01400000000000000004071000000000000df76e8c000000000000000004072000000000000df79aec900000000000000004073000000000000df46296a0000000000000000406b
  | 7 => 0x477726f8d000000000000000149cd00000000000477973962000000000000000149de00000000000477911bf8000000000000000149d100000000000477933390000000000000000149d500000000000477952db6000000000000000149d6000000000004779255e3000000000000000149d400000000000477be41c9000000000000000149e00000000000047765e4d8000000000000000149d4000000000004779938e3000000000000000149d9000000000004778d27cd000000000000000149d800000000000477af10cd000000000000000149db0000000000047777f930000000000000000149c8000000000004776ccff8000000000000000149d60000000000047797308b000000000000000149d3000000000004778c25c4000000000000000149d8000000000004777133b9000000000000000149ca00000000000477a8b54c000000000000000149e000000000000477a6d7d3000000000000000149db00000000000477917b04000000000000000149cd000000000004777eb31d000000000000000149d9000000000004775e15b9000000000000000149ca0000000000047776f2b2000000000000000149d000000000000477ba092a000000000000000149d70000000000047785c3de000000000000000149d3000000000004779ac539000000000000000149d100000000000477a0c429000000000000000149dc00000000000477821ed5000000000000000149cc000000000004778a09b3000000000000000149dc
  | 8 => 0x16dcc9c42c0000000000000006981e000000000016dd055ae900000000000000069824000000000016dca5e47100000000000000069815000000000016dcd22a100000000000000006981b000000000016dce9617b00000000000000069821000000000016dccfbb8f0000000000000006981b000000000016dcccbdd000000000000000069818000000000016dcad4dcf0000000000000006981b000000000016dcfe7d8400000000000000069824000000000016dcc236cd0000000000000006981b000000000016dcd7e27b0000000000000006981e000000000016dcc93ad20000000000000006981b000000000016dcdab5f500000000000000069824000000000016dcd01bc60000000000000006981b000000000016dcb8c6af00000000000000069818000000000016dc9e4cfd00000000000000069818000000000016dce2e7690000000000000006981c000000000016dcd7196500000000000000069819000000000016dcf4e1a300000000000000069822000000000016dcc42b2e0000000000000006981f000000000016dcf3799900000000000000069826000000000016dd0a72ce00000000000000069830000000000016dce1e45700000000000000069819000000000016dce8d73b00000000000000069822000000000016dce546ec0000000000000006981c000000000016dcff253e00000000000000069824000000000016dcd57d300000000000000006981c000000000016dce997b100000000000000069822
  | 9 => 0x75046bf8fb0000000000000021c034000000000075043f8c160000000000000021c026000000000075042c80b70000000000000021c0360000000000750447e1d60000000000000021c030000000000075046b8ad40000000000000021c03200000000007504528c0a0000000000000021c02f0000000000750460f6c70000000000000021c03b0000000000750435a8300000000000000021c02d0000000000750464f7ca0000000000000021c0300000000000750457aed20000000000000021c0300000000000750428a6500000000000000021c02d0000000000750451da690000000000000021c02f00000000007504670a830000000000000021c038000000000075045e85410000000000000021c02f000000000075044ce9670000000000000021c03a000000000075046035e60000000000000021c03e000000000075043b98b70000000000000021c028000000000075046a29c80000000000000021c03500000000007504422f720000000000000021c02b000000000075044d83360000000000000021c0330000000000750480ef500000000000000021c02f000000000075041dc58d0000000000000021c0210000000000750444281e0000000000000021c028000000000075043c3a500000000000000021c02e000000000075045880500000000000000021c02a000000000075043133320000000000000021c027000000000075045adfba0000000000000021c033000000000075048a17390000000000000021c03b
  | 10 => 0x2bcbd7cc5700000000000000251f9900000000002bcbd2789a00000000000000251f9b00000000002bcbdf65f400000000000000251fa600000000002bcbf3300e00000000000000251fa900000000002bcbdf4aef00000000000000251f9e00000000002bcbd7771900000000000000251f9d00000000002bcbddc85f00000000000000251f9f00000000002bcbd6bc6a00000000000000251fa400000000002bcbe46c6800000000000000251fa100000000002bcbfd8b5900000000000000251fab00000000002bcbe74c6200000000000000251faa00000000002bcbe2d68b00000000000000251fa700000000002bcbef72bc00000000000000251fa200000000002bcbf6332800000000000000251fa800000000002bcbf8d23c00000000000000251fab00000000002bcbf4093200000000000000251fa700000000002bcbe33ffe00000000000000251fa500000000002bcbe3aeb200000000000000251fa200000000002bcbd90b3c00000000000000251f9c00000000002bcbd7bf7700000000000000251fa000000000002bcbe7884a00000000000000251f9c00000000002bcbfac4f500000000000000251fb600000000002bcc03048a00000000000000251fb000000000002bcbe31e5100000000000000251fab00000000002bcbef812c00000000000000251fa500000000002bcbf2201300000000000000251fae00000000002bcbe783a300000000000000251fa100000000002bcbdd55d100000000000000251f96
  | _ => 0
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P29
def branches (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : Nat → Nat → Nat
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
  | _,_ => 0
theorem branchEq : load1 = branches (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 28 360448 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 28 360448 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 28 360448 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 28 360448 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 28 360448 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 28 360448 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 28 360448 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 28 360448 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 28 360448 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 28 360448 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 28 360448 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) (i : Nat) (hi : 11 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 i 20 = 0 := by
  have : i = (i-11)+11 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 11 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 28 360448 (root0.val-1)) (key1.decode 28 360448 (root1.val-1)) (key2.decode 28 360448 (root2.val-1)) (key3.decode 28 360448 (root3.val-1)) (key4.decode 28 360448 (root4.val-1)) (key5.decode 28 360448 (root5.val-1)) (key6.decode 28 360448 (root6.val-1)) (key7.decode 28 360448 (root7.val-1)) (key8.decode 28 360448 (root8.val-1)) (key9.decode 28 360448 (root9.val-1)) (key10.decode 28 360448 (root10.val-1)) i hi)
end Astra.P29
end
