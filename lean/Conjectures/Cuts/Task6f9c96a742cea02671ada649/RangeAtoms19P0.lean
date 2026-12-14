import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P19
def plan19 : Spec := ⟨19,11,1434146,5,0xa050c06030b0f1112090e070d1008040201,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (13, 10), (14, 11), (13, 12), (14, 13)]⟩

end Astra.P19
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan19 0 16 := .node 0 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 0) stored0 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan19 16 32 := .node 16 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 16) stored16 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan19 32 48 := .node 32 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 32) stored32 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan19 48 64 := .node 48 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 48) stored48 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan19 64 80 := .node 64 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 64) stored64 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored80 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 80))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node80 : Batch plan19 80 96 := .node 80 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 80) stored80 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan19 96 112 := .node 96 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 96) stored96 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored112 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 112))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node112 : Batch plan19 112 128 := .node 112 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 112) stored112 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan19 128 136 := .node 128 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 128) stored128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored136 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 136))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node136 : Batch plan19 136 138 := .node 136 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 136) stored136 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan19 0 138 :=
  (Batch.join (Batch.join (Batch.join node0 node16) (Batch.join node32 (Batch.join node48 node64))) (Batch.join (Batch.join node80 node96) (Batch.join node112 (Batch.join node128 node136))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored138 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 138))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node138 : Batch plan19 138 154 := .node 138 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 138) stored138 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored154 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 154))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node154 : Batch plan19 154 170 := .node 154 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 154) stored154 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored170 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 170))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node170 : Batch plan19 170 186 := .node 170 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 170) stored170 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored186 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 186))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node186 : Batch plan19 186 202 := .node 186 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 186) stored186 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored202 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 202))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node202 : Batch plan19 202 218 := .node 202 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 202) stored202 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored218 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 218))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node218 : Batch plan19 218 234 := .node 218 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 218) stored218 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored234 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 234))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node234 : Batch plan19 234 250 := .node 234 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 234) stored234 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored250 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 250))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node250 : Batch plan19 250 266 := .node 250 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 250) stored250 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored266 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 266))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node266 : Batch plan19 266 274 := .node 266 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 266) stored266 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored274 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 274))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node274 : Batch plan19 274 276 := .node 274 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 274) stored274 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan19 138 276 :=
  (Batch.join (Batch.join (Batch.join node138 node154) (Batch.join node170 (Batch.join node186 node202))) (Batch.join (Batch.join node218 node234) (Batch.join node250 (Batch.join node266 node274))))
end Astra.P19
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored276 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 276))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node276 : Batch plan19 276 292 := .node 276 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 276) stored276 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored292 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 292))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node292 : Batch plan19 292 308 := .node 292 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 292) stored292 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored308 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 308))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node308 : Batch plan19 308 324 := .node 308 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 308) stored308 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored324 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 324))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node324 : Batch plan19 324 340 := .node 324 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 324) stored324 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored340 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 340))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node340 : Batch plan19 340 356 := .node 340 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 340) stored340 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored356 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 356))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node356 : Batch plan19 356 372 := .node 356 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 356) stored356 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored372 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 372))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node372 : Batch plan19 372 388 := .node 372 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 372) stored372 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored388 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 388))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node388 : Batch plan19 388 404 := .node 388 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 388) stored388 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored404 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 404))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node404 : Batch plan19 404 412 := .node 404 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 404) stored404 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored412 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 412))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node412 : Batch plan19 412 414 := .node 412 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 412) stored412 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan19 276 414 :=
  (Batch.join (Batch.join (Batch.join node276 node292) (Batch.join node308 (Batch.join node324 node340))) (Batch.join (Batch.join node356 node372) (Batch.join node388 (Batch.join node404 node412))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored414 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 414))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node414 : Batch plan19 414 430 := .node 414 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 414) stored414 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored430 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 430))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node430 : Batch plan19 430 446 := .node 430 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 430) stored430 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored446 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 446))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node446 : Batch plan19 446 462 := .node 446 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 446) stored446 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored462 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 462))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node462 : Batch plan19 462 478 := .node 462 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 462) stored462 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored478 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 478))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node478 : Batch plan19 478 494 := .node 478 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 478) stored478 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored494 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 494))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node494 : Batch plan19 494 510 := .node 494 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 494) stored494 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored510 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 510))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node510 : Batch plan19 510 526 := .node 510 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 510) stored510 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored526 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 526))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node526 : Batch plan19 526 542 := .node 526 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 526) stored526 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored542 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 542))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node542 : Batch plan19 542 550 := .node 542 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 542) stored542 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored550 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 550))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node550 : Batch plan19 550 552 := .node 550 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 550) stored550 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan19 414 552 :=
  (Batch.join (Batch.join (Batch.join node414 node430) (Batch.join node446 (Batch.join node462 node478))) (Batch.join (Batch.join node494 node510) (Batch.join node526 (Batch.join node542 node550))))
end Astra.P19
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P19
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored552 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 552))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node552 : Batch plan19 552 568 := .node 552 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 552) stored552 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored568 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 568))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node568 : Batch plan19 568 584 := .node 568 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 568) stored568 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored584 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 584))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node584 : Batch plan19 584 600 := .node 584 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 584) stored584 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored600 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 600))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node600 : Batch plan19 600 616 := .node 600 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 600) stored600 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored616 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 616))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node616 : Batch plan19 616 632 := .node 616 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 616) stored616 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored632 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 632))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node632 : Batch plan19 632 648 := .node 632 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 632) stored632 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored648 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 648))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node648 : Batch plan19 648 664 := .node 648 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 648) stored648 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored664 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 664))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node664 : Batch plan19 664 680 := .node 664 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 664) stored664 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored680 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 680))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node680 : Batch plan19 680 688 := .node 680 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 680) stored680 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored688 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node688 : Batch plan19 688 690 := .node 688 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 688) stored688 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan19 552 690 :=
  (Batch.join (Batch.join (Batch.join node552 node568) (Batch.join node584 (Batch.join node600 node616))) (Batch.join (Batch.join node632 node648) (Batch.join node664 (Batch.join node680 node688))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored690 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 690))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node690 : Batch plan19 690 706 := .node 690 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 690) stored690 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored706 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 706))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node706 : Batch plan19 706 722 := .node 706 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 706) stored706 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored722 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 722))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node722 : Batch plan19 722 738 := .node 722 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 722) stored722 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored738 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 738))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node738 : Batch plan19 738 754 := .node 738 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 738) stored738 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored754 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 754))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node754 : Batch plan19 754 770 := .node 754 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 754) stored754 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored770 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 770))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node770 : Batch plan19 770 786 := .node 770 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 770) stored770 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored786 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 786))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node786 : Batch plan19 786 802 := .node 786 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 786) stored786 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored802 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 802))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node802 : Batch plan19 802 818 := .node 802 4 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan19 4 802) stored802 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored818 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 818))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node818 : Batch plan19 818 826 := .node 818 3 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan19 3 818) stored818 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored826 := held (ensure (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 826))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node826 : Batch plan19 826 828 := .node 826 1 (liftChecked (Archive.down8 147456 8) (Archive.up8 147456 8) (actual plan19 1 826) stored826 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan19 690 828 :=
  (Batch.join (Batch.join (Batch.join node690 node706) (Batch.join node722 (Batch.join node738 node754))) (Batch.join (Batch.join node770 node786) (Batch.join node802 (Batch.join node818 node826))))
end Astra.P19
end
