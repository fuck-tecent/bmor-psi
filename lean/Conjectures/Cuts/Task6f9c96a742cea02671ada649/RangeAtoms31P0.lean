import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells29P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P31
def plan31 : Spec := ⟨31,19,830295,5,0x1507171206020b0e0f050c04161c1e0a18080d191d1411101a131b090301,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (13, 10), (14, 11), (13, 12), (14, 13)]⟩

end Astra.P31
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P31
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan31 0 16 := .node 0 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 0) stored0 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan31 16 32 := .node 16 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 16) stored16 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan31 32 48 := .node 32 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 32) stored32 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan31 48 64 := .node 48 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 48) stored48 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan31 64 80 := .node 64 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 64) stored64 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored80 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 80))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node80 : Batch plan31 80 82 := .node 80 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 80) stored80 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan31 0 82 :=
  (Batch.join (Batch.join node0 (Batch.join node16 node32)) (Batch.join node48 (Batch.join node64 node80)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored82 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 82))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node82 : Batch plan31 82 98 := .node 82 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 82) stored82 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored98 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 98))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node98 : Batch plan31 98 114 := .node 98 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 98) stored98 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored114 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 114))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node114 : Batch plan31 114 130 := .node 114 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 114) stored114 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored130 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 130))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node130 : Batch plan31 130 146 := .node 130 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 130) stored130 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored146 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 146))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node146 : Batch plan31 146 162 := .node 146 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 146) stored146 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored162 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 162))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node162 : Batch plan31 162 164 := .node 162 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 162) stored162 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan31 82 164 :=
  (Batch.join (Batch.join node82 (Batch.join node98 node114)) (Batch.join node130 (Batch.join node146 node162)))
end Astra.P31
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P31
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored164 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 164))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node164 : Batch plan31 164 180 := .node 164 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 164) stored164 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored180 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 180))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node180 : Batch plan31 180 196 := .node 180 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 180) stored180 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored196 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 196))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node196 : Batch plan31 196 212 := .node 196 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 196) stored196 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored212 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 212))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node212 : Batch plan31 212 228 := .node 212 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 212) stored212 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored228 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 228))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node228 : Batch plan31 228 244 := .node 228 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 228) stored228 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored244 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 244))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node244 : Batch plan31 244 246 := .node 244 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 244) stored244 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan31 164 246 :=
  (Batch.join (Batch.join node164 (Batch.join node180 node196)) (Batch.join node212 (Batch.join node228 node244)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored246 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 246))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node246 : Batch plan31 246 262 := .node 246 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 246) stored246 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored262 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 262))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node262 : Batch plan31 262 278 := .node 262 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 262) stored262 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored278 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 278))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node278 : Batch plan31 278 294 := .node 278 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 278) stored278 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored294 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 294))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node294 : Batch plan31 294 310 := .node 294 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 294) stored294 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored310 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 310))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node310 : Batch plan31 310 326 := .node 310 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 310) stored310 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored326 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 326))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node326 : Batch plan31 326 328 := .node 326 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 326) stored326 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan31 246 328 :=
  (Batch.join (Batch.join node246 (Batch.join node262 node278)) (Batch.join node294 (Batch.join node310 node326)))
end Astra.P31
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P31
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored328 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 328))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node328 : Batch plan31 328 344 := .node 328 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 328) stored328 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored344 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 344))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node344 : Batch plan31 344 360 := .node 344 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 344) stored344 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored360 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 360))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node360 : Batch plan31 360 376 := .node 360 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 360) stored360 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored376 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 376))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node376 : Batch plan31 376 392 := .node 376 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 376) stored376 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored392 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 392))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node392 : Batch plan31 392 408 := .node 392 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 392) stored392 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored408 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 408))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node408 : Batch plan31 408 410 := .node 408 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 408) stored408 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan31 328 410 :=
  (Batch.join (Batch.join node328 (Batch.join node344 node360)) (Batch.join node376 (Batch.join node392 node408)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored410 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 410))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node410 : Batch plan31 410 426 := .node 410 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 410) stored410 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored426 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 426))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node426 : Batch plan31 426 442 := .node 426 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 426) stored426 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored442 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 442))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node442 : Batch plan31 442 458 := .node 442 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 442) stored442 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored458 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 458))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node458 : Batch plan31 458 474 := .node 458 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 458) stored458 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored474 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 474))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node474 : Batch plan31 474 490 := .node 474 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 474) stored474 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored490 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 490))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node490 : Batch plan31 490 492 := .node 490 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 490) stored490 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan31 410 492 :=
  (Batch.join (Batch.join node410 (Batch.join node426 node442)) (Batch.join node458 (Batch.join node474 node490)))
end Astra.P31
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P31
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored492 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 492))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node492 : Batch plan31 492 508 := .node 492 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 492) stored492 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored508 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 508))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node508 : Batch plan31 508 524 := .node 508 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 508) stored508 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored524 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 524))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node524 : Batch plan31 524 540 := .node 524 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 524) stored524 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored540 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 540))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node540 : Batch plan31 540 556 := .node 540 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 540) stored540 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored556 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 556))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node556 : Batch plan31 556 572 := .node 556 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 556) stored556 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored572 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 572))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node572 : Batch plan31 572 574 := .node 572 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 572) stored572 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan31 492 574 :=
  (Batch.join (Batch.join node492 (Batch.join node508 node524)) (Batch.join node540 (Batch.join node556 node572)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored574 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 574))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node574 : Batch plan31 574 590 := .node 574 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 574) stored574 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored590 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 590))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node590 : Batch plan31 590 606 := .node 590 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 590) stored590 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored606 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 606))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node606 : Batch plan31 606 622 := .node 606 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 606) stored606 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored622 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 622))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node622 : Batch plan31 622 638 := .node 622 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 622) stored622 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored638 := held (ensure (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 638))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node638 : Batch plan31 638 654 := .node 638 4 (liftChecked (Archive.down8 1966080 8) (Archive.up8 1966080 8) (actual plan31 4 638) stored638 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored654 := held (ensure (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 654))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node654 : Batch plan31 654 656 := .node 654 1 (liftChecked (Archive.down8 245760 8) (Archive.up8 245760 8) (actual plan31 1 654) stored654 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan31 574 656 :=
  (Batch.join (Batch.join node574 (Batch.join node590 node606)) (Batch.join node622 (Batch.join node638 node654)))
end Astra.P31
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P31
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored656 := held (ensure (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 656))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node656 : Batch plan31 656 672 := .node 656 4 (liftChecked (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 656) stored656 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored672 := held (ensure (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 672))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node672 : Batch plan31 672 688 := .node 672 4 (liftChecked (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 672) stored672 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored688 := held (ensure (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node688 : Batch plan31 688 704 := .node 688 4 (liftChecked (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 688) stored688 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored704 := held (ensure (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 704))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node704 : Batch plan31 704 720 := .node 704 4 (liftChecked (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 704) stored704 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored720 := held (ensure (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 720))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node720 : Batch plan31 720 736 := .node 720 4 (liftChecked (Archive.down8 1966080 4) (Archive.up8 1966080 4) (actual plan31 4 720) stored720 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored736 := held (ensure (Archive.down8 245760 4) (Archive.up8 245760 4) (actual plan31 1 736))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node736 : Batch plan31 736 738 := .node 736 1 (liftChecked (Archive.down8 245760 4) (Archive.up8 245760 4) (actual plan31 1 736) stored736 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan31 656 738 :=
  (Batch.join (Batch.join node656 (Batch.join node672 node688)) (Batch.join node704 (Batch.join node720 node736)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored738 := held (ensure (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 738))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node738 : Batch plan31 738 754 := .node 738 4 (liftChecked (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 738) stored738 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored754 := held (ensure (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 754))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node754 : Batch plan31 754 770 := .node 754 4 (liftChecked (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 754) stored754 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored770 := held (ensure (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 770))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node770 : Batch plan31 770 786 := .node 770 4 (liftChecked (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 770) stored770 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored786 := held (ensure (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 786))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node786 : Batch plan31 786 802 := .node 786 4 (liftChecked (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 786) stored786 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored802 := held (ensure (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 802))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node802 : Batch plan31 802 818 := .node 802 4 (liftChecked (Archive.down8 1966080 2) (Archive.up8 1966080 2) (actual plan31 4 802) stored802 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored818 := held (ensure (Archive.down8 245760 2) (Archive.up8 245760 2) (actual plan31 1 818))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node818 : Batch plan31 818 820 := .node 818 1 (liftChecked (Archive.down8 245760 2) (Archive.up8 245760 2) (actual plan31 1 818) stored818 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan31 738 820 :=
  (Batch.join (Batch.join node738 (Batch.join node754 node770)) (Batch.join node786 (Batch.join node802 node818)))
end Astra.P31
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P31
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node820 : Batch plan31 820 828 := .node 820 3 (held (actual plan31 3 820))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node828 : Batch plan31 828 836 := .node 828 3 (held (actual plan31 3 828))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node836 : Batch plan31 836 844 := .node 836 3 (held (actual plan31 3 836))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node844 : Batch plan31 844 852 := .node 844 3 (held (actual plan31 3 844))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node852 : Batch plan31 852 860 := .node 852 3 (held (actual plan31 3 852))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node860 : Batch plan31 860 864 := .node 860 2 (held (actual plan31 2 860))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node864 : Batch plan31 864 868 := .node 864 2 (held (actual plan31 2 864))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node868 : Batch plan31 868 872 := .node 868 2 (held (actual plan31 2 868))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node872 : Batch plan31 872 876 := .node 872 2 (held (actual plan31 2 872))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node876 : Batch plan31 876 880 := .node 876 2 (held (actual plan31 2 876))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node880 : Batch plan31 880 884 := .node 880 2 (held (actual plan31 2 880))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node884 : Batch plan31 884 888 := .node 884 2 (held (actual plan31 2 884))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node888 : Batch plan31 888 892 := .node 888 2 (held (actual plan31 2 888))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node892 : Batch plan31 892 896 := .node 892 2 (held (actual plan31 2 892))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node896 : Batch plan31 896 898 := .node 896 1 (held (actual plan31 1 896))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node898 : Batch plan31 898 900 := .node 898 1 (held (actual plan31 1 898))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node900 : Batch plan31 900 902 := .node 900 1 (held (actual plan31 1 900))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan31 820 902 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node820 node828) (Batch.join node836 node844)) (Batch.join (Batch.join node852 node860) (Batch.join node864 node868))) (Batch.join (Batch.join (Batch.join node872 node876) (Batch.join node880 node884)) (Batch.join (Batch.join node888 node892) (Batch.join node896 (Batch.join node898 node900)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node902 : Batch plan31 902 904 := .node 902 1 (held (actual plan31 1 902))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node904 : Batch plan31 904 906 := .node 904 1 (held (actual plan31 1 904))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node906 : Batch plan31 906 908 := .node 906 1 (held (actual plan31 1 906))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node908 : Batch plan31 908 910 := .node 908 1 (held (actual plan31 1 908))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node910 : Batch plan31 910 912 := .node 910 1 (held (actual plan31 1 910))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node912 : Batch plan31 912 914 := .node 912 1 (held (actual plan31 1 912))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node914 : Batch plan31 914 916 := .node 914 1 (held (actual plan31 1 914))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node916 : Batch plan31 916 932 := .node 916 4 (held (actual plan31 4 916))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node932 : Batch plan31 932 948 := .node 932 4 (held (actual plan31 4 932))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node948 : Batch plan31 948 964 := .node 948 4 (held (actual plan31 4 948))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node964 : Batch plan31 964 980 := .node 964 4 (held (actual plan31 4 964))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node980 : Batch plan31 980 984 := .node 980 2 (held (actual plan31 2 980))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate11 : Batch plan31 902 984 :=
  (Batch.join (Batch.join (Batch.join node902 (Batch.join node904 node906)) (Batch.join node908 (Batch.join node910 node912))) (Batch.join (Batch.join node914 (Batch.join node916 node932)) (Batch.join node948 (Batch.join node964 node980))))
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P31
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 82 0 plate0
  | 1 => panel 82 1 plate1
  | 2 => panel 82 2 plate2
  | 3 => panel 82 3 plate3
  | 4 => panel 82 4 plate4
  | 5 => panel 82 5 plate5
  | 6 => panel 82 6 plate6
  | 7 => panel 82 7 plate7
  | 8 => panel 82 8 plate8
  | 9 => panel 82 9 plate9
  | 10 => panel 82 10 plate10
  | 11 => panel 82 11 plate11
  | _ => fun _ => 0
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P31
def fee1 : Nat → Nat
  | 0 => 31
  | 1 => 110
  | 2 => 444
  | 3 => 2133
  | 4 => 9865
  | 5 => 44955
  | 6 => 205767
  | 7 => 942513
  | 8 => 4315822
  | 9 => 19761950
  | 10 => 90490284
  | 11 => 29319777
  | _ => 0
def key0 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 30 335872 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 30 335872 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 30 335872 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 30 335872 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 30 335872 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 30 335872 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 30 335872 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨1,15,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 30 335872 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨2,10,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 30 335872 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 30 335872 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 30 335872 (fee1 10) key10 (source 10 20))
def key11 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root11 := held (precode 30 335872 (fee1 11) key11 (source 11 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 30 335872 (root0.val-1)
  | 1,_ => key1.decode 30 335872 (root1.val-1)
  | 2,_ => key2.decode 30 335872 (root2.val-1)
  | 3,_ => key3.decode 30 335872 (root3.val-1)
  | 4,_ => key4.decode 30 335872 (root4.val-1)
  | 5,_ => key5.decode 30 335872 (root5.val-1)
  | 6,_ => key6.decode 30 335872 (root6.val-1)
  | 7,_ => key7.decode 30 335872 (root7.val-1)
  | 8,_ => key8.decode 30 335872 (root8.val-1)
  | 9,_ => key9.decode 30 335872 (root9.val-1)
  | 10,_ => key10.decode 30 335872 (root10.val-1)
  | 11,_ => key11.decode 30 335872 (root11.val-1)
  | _,_ => 0
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P31
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P31
def initialValues : Nat → Nat
  | 0 => 0x23718000000000000000000010000000000000008cf600000000000000000000200000000000000000000000000000000000000000000000000000004b06c00000000000000000001000000000000000000000000000000000000000000000000000000045cbd000000000000000000010000000000000001c864000000000000000000010000000000000003121d000000000000000000010000000000000003f3bc000000000000000000010000000000000006843500000000000000000002000000000000000491fc000000000000000000020000000000000002bd81000000000000000000010000000000000000b44e00000000000000000001000000000000000110c80000000000000000000100000000000000012d88000000000000000000010000000000000002f142000000000000000000010000000000000004cdd30000000000000000000100000000000000075d6d000000000000000000020000000000000003e73c0000000000000000000100000000000000042fa4000000000000000000010000000000000000000000000000000000000000000000000000000341290000000000000000000100000000000000020c810000000000000000000100000000000000036ec9000000000000000000020000000000000004d7670000000000000000000100000000000000000000000000000000000000000000000000000006ae6b000000000000000000020000000000000001b06f000000000000000000010000000000000003a5e1000000000000000000010000000000000000000000000000000000000000
  | 1 => 0xb9c5800000000000000000004000000000000000b7a8200000000000000000004000000000000000cbda60000000000000000000400000000000000086017000000000000000000030000000000000009273400000000000000000004000000000000000d0735000000000000000000040000000000000009bd8d00000000000000000004000000000000000c235800000000000000000004000000000000000d9dbb00000000000000000004000000000000000b020b00000000000000000003000000000000000ae6b2000000000000000000040000000000000004ef8700000000000000000002000000000000001183c3000000000000000000050000000000000007fb7e00000000000000000003000000000000000e7d230000000000000000000400000000000000084e66000000000000000000030000000000000004819a000000000000000000020000000000000005ff4a000000000000000000020000000000000010679a00000000000000000005000000000000000a764300000000000000000004000000000000000eb63e00000000000000000005000000000000000cd2d100000000000000000003000000000000000baa4e0000000000000000000300000000000000080c9b000000000000000000030000000000000012c4a000000000000000000005000000000000000cf80a0000000000000000000300000000000000104a0600000000000000000005000000000000000ce3b300000000000000000004000000000000000a457b000000000000000000040000000000000007e1a900000000000000000003
  | 2 => 0x321c3c0000000000000000000e000000000000002c2aa10000000000000000000f0000000000000032231f00000000000000000010000000000000002f94eb0000000000000000000e000000000000002c7d180000000000000000000f000000000000002d8a850000000000000000000e000000000000002e15070000000000000000000e00000000000000367b3700000000000000000010000000000000002613200000000000000000000c000000000000002bf7250000000000000000000e00000000000000369d9000000000000000000011000000000000002fd8120000000000000000000f0000000000000023fe060000000000000000000c000000000000002f077f0000000000000000000f000000000000002f47340000000000000000000f0000000000000036360100000000000000000010000000000000002907f50000000000000000000e000000000000002d3ef10000000000000000000f0000000000000034d3650000000000000000000f000000000000002fabb80000000000000000000e0000000000000025bc1d0000000000000000000c000000000000003772600000000000000000001200000000000000254e9c0000000000000000000e000000000000003ccdb0000000000000000000130000000000000030543f0000000000000000000f000000000000003d233f00000000000000000011000000000000002d66d00000000000000000000d000000000000002955560000000000000000000f000000000000002a850c0000000000000000000e000000000000002f9f470000000000000000000f
  | 3 => 0xecaffb0000000000000000004a00000000000000d752e60000000000000000004200000000000000e54e1b0000000000000000004900000000000000e11d2c0000000000000000004500000000000000e08d150000000000000000004700000000000000e330090000000000000000004900000000000000d8f40c0000000000000000004500000000000000e9cae70000000000000000004800000000000000e1094e0000000000000000004700000000000000e85aa60000000000000000004800000000000000dc00070000000000000000004500000000000000e1d4360000000000000000004800000000000000ec93560000000000000000004a00000000000000f1c8700000000000000000004a00000000000000e2093c0000000000000000004700000000000000df6e400000000000000000004600000000000000eb1c010000000000000000004b00000000000000ceaf670000000000000000004300000000000000e040920000000000000000004900000000000000e816ef0000000000000000004800000000000000e474210000000000000000004800000000000000e8d23c0000000000000000004700000000000000f0efec0000000000000000004900000000000000da61950000000000000000004300000000000000e132850000000000000000004500000000000000edf2620000000000000000004900000000000000e969750000000000000000004700000000000000e02afc0000000000000000004600000000000000db83b70000000000000000004700000000000000d943cf00000000000000000045
  | 4 => 0x424581b00000000000000000149000000000000042938fc0000000000000000014e0000000000000408bb0900000000000000000147000000000000042c90e30000000000000000014e000000000000041c0ae40000000000000000014a0000000000000422a1100000000000000000014a0000000000000415af310000000000000000014b00000000000004136d000000000000000000014800000000000004145b2f0000000000000000014a000000000000041152e1000000000000000001470000000000000410dc9000000000000000000148000000000000040ee91c0000000000000000014a0000000000000418657200000000000000000145000000000000041807cc000000000000000001470000000000000411c5db00000000000000000147000000000000042204b40000000000000000014b0000000000000425f97e0000000000000000014b000000000000040ea915000000000000000001460000000000000405b69200000000000000000145000000000000041e97bc0000000000000000014a000000000000041b7c0900000000000000000149000000000000040d61d1000000000000000001460000000000000422fabd0000000000000000014a0000000000000419b18d0000000000000000014a0000000000000417cda800000000000000000149000000000000041ff98800000000000000000147000000000000040430d700000000000000000145000000000000041b2a760000000000000000014b00000000000004073e1d00000000000000000146000000000000041ae12e0000000000000000014c
  | 5 => 0x12a121cc000000000000000005d700000000000012b9aa2f000000000000000005dc00000000000012a64921000000000000000005db000000000000129f0d13000000000000000005d600000000000012a9f655000000000000000005da00000000000012bfd91c000000000000000005dd00000000000012bb00a8000000000000000005df0000000000001299bdf6000000000000000005d400000000000012b4ea4f000000000000000005df000000000000128f426c000000000000000005d400000000000012ac9682000000000000000005dc000000000000128b4f57000000000000000005d600000000000012a725cb000000000000000005da00000000000012a56182000000000000000005dc00000000000012b3d09a000000000000000005db000000000000129da774000000000000000005d7000000000000129af327000000000000000005d600000000000012b505b9000000000000000005e2000000000000129e3dad000000000000000005da00000000000012aa5d62000000000000000005db000000000000129fd0d9000000000000000005d9000000000000129b0ea1000000000000000005d600000000000012b776b8000000000000000005de00000000000012a329ba000000000000000005d700000000000012bbf395000000000000000005e200000000000012b70b6a000000000000000005db00000000000012af86ea000000000000000005dd00000000000012a04453000000000000000005dc00000000000012a59cce000000000000000005da00000000000012b38881000000000000000005df
  | 6 => 0x557b251b00000000000000001acd00000000000055867e2c00000000000000001acd0000000000005552d9a300000000000000001ac30000000000005567217c00000000000000001acd000000000000556072bf00000000000000001ac50000000000005588e43800000000000000001acd000000000000556e5db900000000000000001aca000000000000556dc09400000000000000001acc0000000000005583acc000000000000000001ad000000000000055720e5100000000000000001ad0000000000000558802cd00000000000000001ad0000000000000555a537d00000000000000001acc0000000000005576356700000000000000001acd0000000000005573c52200000000000000001acc0000000000005581a8f100000000000000001ace000000000000556c066100000000000000001acd000000000000556b102000000000000000001acb000000000000557f9a8500000000000000001acf000000000000556dd18b00000000000000001ac80000000000005559239900000000000000001ac7000000000000556bc68a00000000000000001ace00000000000055802cef00000000000000001ad30000000000005553950e00000000000000001ac40000000000005569cffc00000000000000001ac8000000000000555234b500000000000000001ac2000000000000556ffd6a00000000000000001aca00000000000055694e5d00000000000000001ac9000000000000555367e600000000000000001ac7000000000000557851c400000000000000001ace000000000000556d7f8e00000000000000001ac5
  | 7 => 0x1874f890a00000000000000007abb00000000000187327a6b00000000000000007aaf000000000001874fcfb100000000000000007abe0000000000018770686d00000000000000007ac3000000000001874bc89f00000000000000007aba0000000000018768ccb500000000000000007aba000000000001876d4ba700000000000000007abc0000000000018745425400000000000000007ab90000000000018731590a00000000000000007aad0000000000018752f0de00000000000000007abc0000000000018738ee5000000000000000007aaf0000000000018767519500000000000000007ac1000000000001875fa71600000000000000007abd000000000001873a75da00000000000000007ab1000000000001873bb47b00000000000000007ab50000000000018747407a00000000000000007ab5000000000001875fd4c100000000000000007abb000000000001874af84400000000000000007ab80000000000018769cb0900000000000000007ac0000000000001872149bb00000000000000007ab6000000000001873b119b00000000000000007ab10000000000018763a3d100000000000000007aba000000000001874e6e1600000000000000007abc000000000001874e0dc000000000000000007abd0000000000018760ce6b00000000000000007abe000000000001874dd2f200000000000000007ab800000000000187733eb900000000000000007ac1000000000001874aafc300000000000000007ab8000000000001874bdef500000000000000007abd0000000000018736f85d00000000000000007ab3
  | 8 => 0x6ffc8eac2000000000000000231f4000000000006ffc69b2b000000000000000231f7000000000006ffcf0723000000000000000231f5000000000006ffb90f69000000000000000231e9000000000006fff0688a000000000000000231ff000000000006ffe67460000000000000000231f5000000000006ffe8b0df000000000000000231f4000000000006ffa4cd75000000000000000231f3000000000006ffd83e55000000000000000231f8000000000006ffebb513000000000000000231fe000000000006ffd0de8c000000000000000231f6000000000006ffbf1994000000000000000231ed000000000006ffaa5b57000000000000000231eb000000000006ffaf09c2000000000000000231f0000000000006ffd51c1f000000000000000231fd000000000006ffe0fd0d000000000000000231f8000000000006ffdaa711000000000000000231f6000000000006ffb8ebd0000000000000000231ed000000000006ffbdbed8000000000000000231ed000000000006ffd5408d000000000000000231fd000000000006ffc72816000000000000000231f9000000000006ffc70ce4000000000000000231f1000000000006ffcd25c6000000000000000231f4000000000006ffaf382c000000000000000231f3000000000006ffbe740b000000000000000231ec000000000006ffb81dd1000000000000000231f4000000000006ffdc8af8000000000000000231f40000000000070000ebdc000000000000000231fe000000000006ffc70375000000000000000231f3000000000006fff3fba8000000000000000231fe
  | 9 => 0x200c84e7d8000000000000000a0d260000000000200c9e54cf000000000000000a0d300000000000200c96fc34000000000000000a0d2c0000000000200cb04b4e000000000000000a0d2e0000000000200ca35d3e000000000000000a0d280000000000200c871805000000000000000a0d1d0000000000200c89685d000000000000000a0d240000000000200cab1ec4000000000000000a0d350000000000200cc0d62b000000000000000a0d2f0000000000200c96d3d8000000000000000a0d240000000000200ca2695e000000000000000a0d2c0000000000200c8a47aa000000000000000a0d2b0000000000200ca1042b000000000000000a0d330000000000200cbf3ee0000000000000000a0d3a0000000000200c8b7b34000000000000000a0d240000000000200cb489ea000000000000000a0d2f0000000000200ca1b826000000000000000a0d290000000000200c8956ce000000000000000a0d2d0000000000200c8f8be7000000000000000a0d310000000000200c6d1e2b000000000000000a0d1d0000000000200ca2a33b000000000000000a0d310000000000200cc8ac51000000000000000a0d310000000000200c8f64d2000000000000000a0d280000000000200cb948e9000000000000000a0d370000000000200caa8ddd000000000000000a0d2f0000000000200c9b33b8000000000000000a0d2f0000000000200ca8f441000000000000000a0d280000000000200ca53a06000000000000000a0d280000000000200cac1c56000000000000000a0d2d0000000000200c8e6a03000000000000000a0d26
  | 10 => 0x92c130ad81000000000000002e069b000000000092c0f6b76c000000000000002e068f000000000092c0fc8c6f000000000000002e0692000000000092c1758a36000000000000002e06a3000000000092c10c51b5000000000000002e0696000000000092c132dde8000000000000002e069f000000000092c1141257000000000000002e069a000000000092c133622e000000000000002e0694000000000092c1281464000000000000002e0695000000000092c129035e000000000000002e0698000000000092c0e2ee39000000000000002e068e000000000092c126240d000000000000002e069b000000000092c108d265000000000000002e068e000000000092c14bc92f000000000000002e069c000000000092c1583908000000000000002e06a1000000000092c0eb694e000000000000002e068e000000000092c111828c000000000000002e068f000000000092c13f1df8000000000000002e069f000000000092c1113673000000000000002e0697000000000092c127ca1a000000000000002e06a1000000000092c12ca50d000000000000002e069b000000000092c11560c0000000000000002e068c000000000092c1300171000000000000002e069f000000000092c11a845a000000000000002e0690000000000092c1138adf000000000000002e0696000000000092c0dc3406000000000000002e0687000000000092c11ee479000000000000002e0695000000000092c146a0d9000000000000002e069c000000000092c13af919000000000000002e0695000000000092c124a267000000000000002e069c
  | 11 => 0x5e1fdd610000000000000000ee9a8000000000005e201d1b4000000000000000ee9bf000000000005e1fc04a2000000000000000ee9b3000000000005e2026c9b000000000000000ee9a5000000000005e1fc69ad000000000000000ee9af000000000005e1fc28f4000000000000000ee9a6000000000005e1fb25ca000000000000000ee9ab000000000005e1f76a7d000000000000000ee9a0000000000005e1ff766e000000000000000ee9ac000000000005e1f36cd8000000000000000ee997000000000005e1ff120d000000000000000ee9bb000000000005e2048baf000000000000000ee9b3000000000005e20178f3000000000000000ee9ba000000000005e20302e2000000000000000ee9ad000000000005e200cde0000000000000000ee9a4000000000005e1fdf2e7000000000000000ee9bb000000000005e1fadbf3000000000000000ee9b1000000000005e201b163000000000000000ee9af000000000005e2011b34000000000000000ee9b3000000000005e1fc5a03000000000000000ee9ab000000000005e1f71334000000000000000ee9a0000000000005e1fe9755000000000000000ee9af000000000005e1ffa409000000000000000ee9ae000000000005e1fbff2a000000000000000ee9ab000000000005e1f51bf4000000000000000ee9a4000000000005e20aa0aa000000000000000ee9c8000000000005e2034283000000000000000ee9b5000000000005e1fb0fb0000000000000000ee9a2000000000005e2024e65000000000000000ee9b3000000000005e20233bf000000000000000ee9af
  | _ => 0
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P31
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
theorem branchEq : load1 = branches (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 30 335872 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 30 335872 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 30 335872 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 30 335872 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 30 335872 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 30 335872 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 30 335872 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 30 335872 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 30 335872 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 30 335872 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 30 335872 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branch11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 11 20 = a11 := rfl
theorem saved11 : load1 11 20 = key11.decode 30 335872 (root11.val-1) :=
  (congrFun (congrFun branchEq 11) 20).trans (branch11 (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) (i : Nat) (hi : 12 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i 20 = 0 := by
  have : i = (i-12)+12 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 12 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 30 335872 (root0.val-1)) (key1.decode 30 335872 (root1.val-1)) (key2.decode 30 335872 (root2.val-1)) (key3.decode 30 335872 (root3.val-1)) (key4.decode 30 335872 (root4.val-1)) (key5.decode 30 335872 (root5.val-1)) (key6.decode 30 335872 (root6.val-1)) (key7.decode 30 335872 (root7.val-1)) (key8.decode 30 335872 (root8.val-1)) (key9.decode 30 335872 (root9.val-1)) (key10.decode 30 335872 (root10.val-1)) (key11.decode 30 335872 (root11.val-1)) i hi)
end Astra.P31
end
