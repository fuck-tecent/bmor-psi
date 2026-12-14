import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows13
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P43
def plan43 : Spec := ⟨43,22,717073,6,0x1d1808111415071f270d210b1206020f051022282a0e13231a1716240c041e0a201925291c261b090301,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (20, 8), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8)]⟩

end Astra.P43
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan43 0 8 := .node 0 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 0) stored0 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored8 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 8))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node8 : Batch plan43 8 16 := .node 8 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 8) stored8 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan43 16 24 := .node 16 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 16) stored16 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored24 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 24))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node24 : Batch plan43 24 32 := .node 24 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 24) stored24 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan43 32 40 := .node 32 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 32) stored32 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored40 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 40))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node40 : Batch plan43 40 48 := .node 40 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 40) stored40 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan43 48 56 := .node 48 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 48) stored48 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored56 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 56))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node56 : Batch plan43 56 58 := .node 56 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 56) stored56 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan43 0 58 :=
  (Batch.join (Batch.join (Batch.join node0 node8) (Batch.join node16 node24)) (Batch.join (Batch.join node32 node40) (Batch.join node48 node56)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored58 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 58))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node58 : Batch plan43 58 66 := .node 58 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 58) stored58 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored66 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 66))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node66 : Batch plan43 66 74 := .node 66 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 66) stored66 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored74 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 74))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node74 : Batch plan43 74 82 := .node 74 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 74) stored74 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored82 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 82))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node82 : Batch plan43 82 90 := .node 82 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 82) stored82 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored90 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 90))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node90 : Batch plan43 90 98 := .node 90 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 90) stored90 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored98 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 98))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node98 : Batch plan43 98 106 := .node 98 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 98) stored98 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored106 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 106))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node106 : Batch plan43 106 114 := .node 106 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 106) stored106 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored114 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 114))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node114 : Batch plan43 114 116 := .node 114 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 114) stored114 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan43 58 116 :=
  (Batch.join (Batch.join (Batch.join node58 node66) (Batch.join node74 node82)) (Batch.join (Batch.join node90 node98) (Batch.join node106 node114)))
end Astra.P43
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored116 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 116))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node116 : Batch plan43 116 124 := .node 116 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 116) stored116 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored124 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 124))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node124 : Batch plan43 124 132 := .node 124 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 124) stored124 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored132 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 132))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node132 : Batch plan43 132 140 := .node 132 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 132) stored132 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored140 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 140))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node140 : Batch plan43 140 148 := .node 140 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 140) stored140 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored148 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 148))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node148 : Batch plan43 148 156 := .node 148 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 148) stored148 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored156 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 156))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node156 : Batch plan43 156 164 := .node 156 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 156) stored156 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored164 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 164))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node164 : Batch plan43 164 172 := .node 164 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 164) stored164 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored172 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 172))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node172 : Batch plan43 172 174 := .node 172 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 172) stored172 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan43 116 174 :=
  (Batch.join (Batch.join (Batch.join node116 node124) (Batch.join node132 node140)) (Batch.join (Batch.join node148 node156) (Batch.join node164 node172)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored174 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 174))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node174 : Batch plan43 174 182 := .node 174 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 174) stored174 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored182 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 182))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node182 : Batch plan43 182 190 := .node 182 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 182) stored182 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored190 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 190))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node190 : Batch plan43 190 198 := .node 190 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 190) stored190 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored198 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 198))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node198 : Batch plan43 198 206 := .node 198 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 198) stored198 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored206 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 206))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node206 : Batch plan43 206 214 := .node 206 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 206) stored206 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored214 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 214))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node214 : Batch plan43 214 222 := .node 214 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 214) stored214 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored222 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 222))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node222 : Batch plan43 222 230 := .node 222 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 222) stored222 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored230 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 230))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node230 : Batch plan43 230 232 := .node 230 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 230) stored230 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan43 174 232 :=
  (Batch.join (Batch.join (Batch.join node174 node182) (Batch.join node190 node198)) (Batch.join (Batch.join node206 node214) (Batch.join node222 node230)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored232 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 232))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node232 : Batch plan43 232 240 := .node 232 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 232) stored232 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored240 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 240))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node240 : Batch plan43 240 248 := .node 240 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 240) stored240 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored248 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 248))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node248 : Batch plan43 248 256 := .node 248 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 248) stored248 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored256 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 256))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node256 : Batch plan43 256 264 := .node 256 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 256) stored256 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored264 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 264))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node264 : Batch plan43 264 272 := .node 264 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 264) stored264 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored272 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 272))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node272 : Batch plan43 272 280 := .node 272 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 272) stored272 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored280 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 280))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node280 : Batch plan43 280 288 := .node 280 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 280) stored280 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored288 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 288))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node288 : Batch plan43 288 290 := .node 288 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 288) stored288 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan43 232 290 :=
  (Batch.join (Batch.join (Batch.join node232 node240) (Batch.join node248 node256)) (Batch.join (Batch.join node264 node272) (Batch.join node280 node288)))
end Astra.P43
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored290 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 290))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node290 : Batch plan43 290 298 := .node 290 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 290) stored290 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored298 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 298))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node298 : Batch plan43 298 306 := .node 298 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 298) stored298 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored306 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 306))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node306 : Batch plan43 306 314 := .node 306 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 306) stored306 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored314 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 314))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node314 : Batch plan43 314 322 := .node 314 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 314) stored314 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored322 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 322))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node322 : Batch plan43 322 330 := .node 322 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 322) stored322 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored330 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 330))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node330 : Batch plan43 330 338 := .node 330 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 330) stored330 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored338 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 338))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node338 : Batch plan43 338 346 := .node 338 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 338) stored338 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored346 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 346))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node346 : Batch plan43 346 348 := .node 346 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 346) stored346 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan43 290 348 :=
  (Batch.join (Batch.join (Batch.join node290 node298) (Batch.join node306 node314)) (Batch.join (Batch.join node322 node330) (Batch.join node338 node346)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored348 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 348))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node348 : Batch plan43 348 356 := .node 348 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 348) stored348 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored356 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 356))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node356 : Batch plan43 356 364 := .node 356 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 356) stored356 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored364 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 364))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node364 : Batch plan43 364 372 := .node 364 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 364) stored364 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored372 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 372))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node372 : Batch plan43 372 380 := .node 372 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 372) stored372 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored380 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 380))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node380 : Batch plan43 380 388 := .node 380 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 380) stored380 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored388 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 388))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node388 : Batch plan43 388 396 := .node 388 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 388) stored388 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored396 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 396))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node396 : Batch plan43 396 404 := .node 396 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 396) stored396 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored404 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 404))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node404 : Batch plan43 404 406 := .node 404 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 404) stored404 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan43 348 406 :=
  (Batch.join (Batch.join (Batch.join node348 node356) (Batch.join node364 node372)) (Batch.join (Batch.join node380 node388) (Batch.join node396 node404)))
end Astra.P43
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored406 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 406))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node406 : Batch plan43 406 414 := .node 406 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 406) stored406 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored414 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 414))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node414 : Batch plan43 414 422 := .node 414 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 414) stored414 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored422 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 422))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node422 : Batch plan43 422 430 := .node 422 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 422) stored422 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored430 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 430))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node430 : Batch plan43 430 438 := .node 430 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 430) stored430 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored438 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 438))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node438 : Batch plan43 438 446 := .node 438 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 438) stored438 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored446 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 446))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node446 : Batch plan43 446 454 := .node 446 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 446) stored446 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored454 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 454))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node454 : Batch plan43 454 462 := .node 454 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 454) stored454 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored462 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 462))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node462 : Batch plan43 462 464 := .node 462 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 462) stored462 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan43 406 464 :=
  (Batch.join (Batch.join (Batch.join node406 node414) (Batch.join node422 node430)) (Batch.join (Batch.join node438 node446) (Batch.join node454 node462)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored464 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 464))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node464 : Batch plan43 464 472 := .node 464 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 464) stored464 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored472 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 472))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node472 : Batch plan43 472 480 := .node 472 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 472) stored472 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored480 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 480))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node480 : Batch plan43 480 488 := .node 480 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 480) stored480 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored488 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 488))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node488 : Batch plan43 488 496 := .node 488 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 488) stored488 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored496 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 496))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node496 : Batch plan43 496 504 := .node 496 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 496) stored496 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored504 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 504))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node504 : Batch plan43 504 512 := .node 504 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 504) stored504 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored512 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 512))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node512 : Batch plan43 512 520 := .node 512 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 512) stored512 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored520 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 520))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node520 : Batch plan43 520 522 := .node 520 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 520) stored520 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan43 464 522 :=
  (Batch.join (Batch.join (Batch.join node464 node472) (Batch.join node480 node488)) (Batch.join (Batch.join node496 node504) (Batch.join node512 node520)))
end Astra.P43
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored522 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 522))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node522 : Batch plan43 522 530 := .node 522 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 522) stored522 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored530 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 530))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node530 : Batch plan43 530 538 := .node 530 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 530) stored530 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored538 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 538))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node538 : Batch plan43 538 546 := .node 538 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 538) stored538 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored546 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 546))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node546 : Batch plan43 546 554 := .node 546 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 546) stored546 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored554 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 554))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node554 : Batch plan43 554 562 := .node 554 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 554) stored554 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored562 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 562))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node562 : Batch plan43 562 570 := .node 562 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 562) stored562 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored570 := held (ensure (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 570))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node570 : Batch plan43 570 578 := .node 570 3 (liftChecked (Archive.down8 1376256 8) (Archive.up8 1376256 8) (actual plan43 3 570) stored570 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored578 := held (ensure (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 578))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node578 : Batch plan43 578 580 := .node 578 1 (liftChecked (Archive.down8 344064 8) (Archive.up8 344064 8) (actual plan43 1 578) stored578 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan43 522 580 :=
  (Batch.join (Batch.join (Batch.join node522 node530) (Batch.join node538 node546)) (Batch.join (Batch.join node554 node562) (Batch.join node570 node578)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored580 := held (ensure (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 580))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node580 : Batch plan43 580 588 := .node 580 3 (liftChecked (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 580) stored580 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored588 := held (ensure (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 588))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node588 : Batch plan43 588 596 := .node 588 3 (liftChecked (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 588) stored588 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored596 := held (ensure (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 596))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node596 : Batch plan43 596 604 := .node 596 3 (liftChecked (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 596) stored596 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored604 := held (ensure (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 604))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node604 : Batch plan43 604 612 := .node 604 3 (liftChecked (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 604) stored604 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored612 := held (ensure (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 612))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node612 : Batch plan43 612 620 := .node 612 3 (liftChecked (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 612) stored612 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored620 := held (ensure (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 620))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node620 : Batch plan43 620 628 := .node 620 3 (liftChecked (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 620) stored620 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored628 := held (ensure (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 628))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node628 : Batch plan43 628 636 := .node 628 3 (liftChecked (Archive.down8 1376256 4) (Archive.up8 1376256 4) (actual plan43 3 628) stored628 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored636 := held (ensure (Archive.down8 344064 4) (Archive.up8 344064 4) (actual plan43 1 636))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node636 : Batch plan43 636 638 := .node 636 1 (liftChecked (Archive.down8 344064 4) (Archive.up8 344064 4) (actual plan43 1 636) stored636 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan43 580 638 :=
  (Batch.join (Batch.join (Batch.join node580 node588) (Batch.join node596 node604)) (Batch.join (Batch.join node612 node620) (Batch.join node628 node636)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored638 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 638))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node638 : Batch plan43 638 646 := .node 638 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 638) stored638 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored646 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 646))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node646 : Batch plan43 646 654 := .node 646 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 646) stored646 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored654 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 654))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node654 : Batch plan43 654 662 := .node 654 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 654) stored654 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored662 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 662))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node662 : Batch plan43 662 670 := .node 662 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 662) stored662 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored670 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 670))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node670 : Batch plan43 670 678 := .node 670 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 670) stored670 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored678 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 678))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node678 : Batch plan43 678 686 := .node 678 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 678) stored678 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored686 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 686))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node686 : Batch plan43 686 694 := .node 686 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 686) stored686 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored694 := held (ensure (Archive.down8 344064 2) (Archive.up8 344064 2) (actual plan43 1 694))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node694 : Batch plan43 694 696 := .node 694 1 (liftChecked (Archive.down8 344064 2) (Archive.up8 344064 2) (actual plan43 1 694) stored694 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate11 : Batch plan43 638 696 :=
  (Batch.join (Batch.join (Batch.join node638 node646) (Batch.join node654 node662)) (Batch.join (Batch.join node670 node678) (Batch.join node686 node694)))
end Astra.P43
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored696 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 696))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node696 : Batch plan43 696 704 := .node 696 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 696) stored696 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored704 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 704))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node704 : Batch plan43 704 712 := .node 704 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 704) stored704 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored712 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 712))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node712 : Batch plan43 712 720 := .node 712 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 712) stored712 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored720 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 720))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node720 : Batch plan43 720 728 := .node 720 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 720) stored720 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored728 := held (ensure (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 728))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node728 : Batch plan43 728 736 := .node 728 3 (liftChecked (Archive.down8 1376256 2) (Archive.up8 1376256 2) (actual plan43 3 728) stored728 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored736 := held (ensure (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 736))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node736 : Batch plan43 736 740 := .node 736 2 (liftChecked (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 736) stored736 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored740 := held (ensure (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 740))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node740 : Batch plan43 740 744 := .node 740 2 (liftChecked (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 740) stored740 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored744 := held (ensure (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 744))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node744 : Batch plan43 744 748 := .node 744 2 (liftChecked (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 744) stored744 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored748 := held (ensure (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 748))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node748 : Batch plan43 748 752 := .node 748 2 (liftChecked (Archive.down8 688128 2) (Archive.up8 688128 2) (actual plan43 2 748) stored748 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored752 := held (ensure (Archive.down8 344064 2) (Archive.up8 344064 2) (actual plan43 1 752))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node752 : Batch plan43 752 754 := .node 752 1 (liftChecked (Archive.down8 344064 2) (Archive.up8 344064 2) (actual plan43 1 752) stored752 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate12 : Batch plan43 696 754 :=
  (Batch.join (Batch.join (Batch.join node696 node704) (Batch.join node712 (Batch.join node720 node728))) (Batch.join (Batch.join node736 node740) (Batch.join node744 (Batch.join node748 node752))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node754 : Batch plan43 754 758 := .node 754 2 (held (actual plan43 2 754))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node758 : Batch plan43 758 762 := .node 758 2 (held (actual plan43 2 758))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node762 : Batch plan43 762 766 := .node 762 2 (held (actual plan43 2 762))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node766 : Batch plan43 766 770 := .node 766 2 (held (actual plan43 2 766))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node770 : Batch plan43 770 772 := .node 770 1 (held (actual plan43 1 770))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node772 : Batch plan43 772 774 := .node 772 1 (held (actual plan43 1 772))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node774 : Batch plan43 774 776 := .node 774 1 (held (actual plan43 1 774))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node776 : Batch plan43 776 778 := .node 776 1 (held (actual plan43 1 776))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node778 : Batch plan43 778 780 := .node 778 1 (held (actual plan43 1 778))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node780 : Batch plan43 780 782 := .node 780 1 (held (actual plan43 1 780))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node782 : Batch plan43 782 784 := .node 782 1 (held (actual plan43 1 782))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node784 : Batch plan43 784 786 := .node 784 1 (held (actual plan43 1 784))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node786 : Batch plan43 786 788 := .node 786 1 (held (actual plan43 1 786))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node788 : Batch plan43 788 790 := .node 788 1 (held (actual plan43 1 788))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node790 : Batch plan43 790 798 := .node 790 3 (held (actual plan43 3 790))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node798 : Batch plan43 798 806 := .node 798 3 (held (actual plan43 3 798))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node806 : Batch plan43 806 810 := .node 806 2 (held (actual plan43 2 806))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node810 : Batch plan43 810 812 := .node 810 1 (held (actual plan43 1 810))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate13 : Batch plan43 754 812 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node754 node758) (Batch.join node762 node766)) (Batch.join (Batch.join node770 node772) (Batch.join node774 (Batch.join node776 node778)))) (Batch.join (Batch.join (Batch.join node780 node782) (Batch.join node784 node786)) (Batch.join (Batch.join node788 node790) (Batch.join node798 (Batch.join node806 node810)))))
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P43
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 58 0 plate0
  | 1 => panel 58 1 plate1
  | 2 => panel 58 2 plate2
  | 3 => panel 58 3 plate3
  | 4 => panel 58 4 plate4
  | 5 => panel 58 5 plate5
  | 6 => panel 58 6 plate6
  | 7 => panel 58 7 plate7
  | 8 => panel 58 8 plate8
  | 9 => panel 58 9 plate9
  | 10 => panel 58 10 plate10
  | 11 => panel 58 11 plate11
  | 12 => panel 58 12 plate12
  | 13 => panel 58 13 plate13
  | _ => fun _ => 0
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P43
def fee1 : Nat → Nat
  | 0 => 21
  | 1 => 62
  | 2 => 182
  | 3 => 605
  | 4 => 2197
  | 5 => 7713
  | 6 => 26691
  | 7 => 92647
  | 8 => 322135
  | 9 => 1120282
  | 10 => 3894954
  | 11 => 13541462
  | 12 => 47079862
  | 13 => 75630544
  | _ => 0
def key0 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 42 237568 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 42 237568 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 42 237568 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 42 237568 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 42 237568 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 42 237568 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 42 237568 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 42 237568 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 42 237568 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨1,14,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 42 237568 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨2,9,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 42 237568 (fee1 10) key10 (source 10 20))
def key11 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root11 := held (precode 42 237568 (fee1 11) key11 (source 11 20))
def key12 : Codec := ⟨4,5,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root12 := held (precode 42 237568 (fee1 12) key12 (source 12 20))
def key13 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root13 := held (precode 42 237568 (fee1 13) key13 (source 13 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 42 237568 (root0.val-1)
  | 1,_ => key1.decode 42 237568 (root1.val-1)
  | 2,_ => key2.decode 42 237568 (root2.val-1)
  | 3,_ => key3.decode 42 237568 (root3.val-1)
  | 4,_ => key4.decode 42 237568 (root4.val-1)
  | 5,_ => key5.decode 42 237568 (root5.val-1)
  | 6,_ => key6.decode 42 237568 (root6.val-1)
  | 7,_ => key7.decode 42 237568 (root7.val-1)
  | 8,_ => key8.decode 42 237568 (root8.val-1)
  | 9,_ => key9.decode 42 237568 (root9.val-1)
  | 10,_ => key10.decode 42 237568 (root10.val-1)
  | 11,_ => key11.decode 42 237568 (root11.val-1)
  | 12,_ => key12.decode 42 237568 (root12.val-1)
  | 13,_ => key13.decode 42 237568 (root13.val-1)
  | _,_ => 0
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P43
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P43
def initialValues : Nat → Nat
  | 0 => 0x14a480000000000000000000100000000000000035efa0000000000000000000100000000000000028a8a0000000000000000000100000000000000039d82000000000000000000010000000000000002a6ea000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025dd8000000000000000000010000000000000001046900000000000000000001000000000000000000000000000000000000000000000000000000033da00000000000000000000100000000000000027bf00000000000000000000100000000000000000000000000000000000000000000000000000000eb960000000000000000000100000000000000000000000000000000000000000000000000000001e9c300000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4b50000000000000000000100000000000000000000000000000000000000000000000000000001c4fb0000000000000000000100000000000000000000000000000000000000000000000000000000423e0000000000000000000100000000000000018a27000000000000000000010000000000000004057c000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003268800000000000000000001000000000000000175770000000000000000000100000000000000000000000000000000000000000000000000000002cf8c00000000000000000001000000000000000000000000000000000000000000000000000000021dbe000000000000000000010000000000000000000000000000000000000000
  | 1 => 0x2a8e50000000000000000000100000000000000015d6700000000000000000001000000000000000129cd00000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be33000000000000000000010000000000000000861f00000000000000000001000000000000000346a4000000000000000000010000000000000003bd33000000000000000000020000000000000004e3f600000000000000000002000000000000000349dd000000000000000000010000000000000001b577000000000000000000010000000000000004c0100000000000000000000200000000000000057b09000000000000000000020000000000000002c82c0000000000000000000100000000000000028c670000000000000000000100000000000000041c080000000000000000000200000000000000022fbe000000000000000000010000000000000003436f0000000000000000000200000000000000000000000000000000000000000000000000000001937b0000000000000000000100000000000000078bdf000000000000000000030000000000000005b4bb000000000000000000030000000000000004a9e3000000000000000000020000000000000004e53d00000000000000000002000000000000000472c9000000000000000000020000000000000002f4f20000000000000000000200000000000000076f990000000000000000000300000000000000035d530000000000000000000200000000000000000000000000000000000000000000000000000005d780000000000000000000020000000000000004f8d8000000000000000000020000000000000002ff80000000000000000000010000000000000002a8ba0000000000000000000200000000000000035045000000000000000000010000000000000000000000000000000000000000000000000000000024750000000000000000000100000000000000005271000000000000000000010000000000000004152700000000000000000002000000000000000630780000000000000000000300000000000000058b0f000000000000000000020000000000000003814100000000000000000002
  | 2 => 0x8bb78000000000000000000040000000000000005889d0000000000000000000200000000000000082724000000000000000000050000000000000006c15d00000000000000000004000000000000000f60d700000000000000000006000000000000000acf9000000000000000000005000000000000000674e600000000000000000004000000000000000e067500000000000000000007000000000000000521eb00000000000000000003000000000000000aba8900000000000000000005000000000000000ea9b800000000000000000005000000000000000899da000000000000000000040000000000000008e17c000000000000000000040000000000000007b4ef000000000000000000030000000000000008685b0000000000000000000500000000000000007fb5000000000000000000010000000000000008b9e300000000000000000005000000000000000b3ba400000000000000000005000000000000000a1b1e00000000000000000005000000000000000a21d6000000000000000000050000000000000009e607000000000000000000060000000000000007377f00000000000000000003000000000000000acb3c00000000000000000004000000000000000a3d0400000000000000000004000000000000000bec7e00000000000000000005000000000000000c418700000000000000000005000000000000000a4e4d00000000000000000004000000000000000763a500000000000000000003000000000000000764110000000000000000000500000000000000061c9b000000000000000000040000000000000008fdc100000000000000000004000000000000000a312200000000000000000005000000000000000e37f00000000000000000000600000000000000077eeb00000000000000000004000000000000000b0db3000000000000000000050000000000000000d1f700000000000000000002000000000000000c60d300000000000000000006000000000000000a70f400000000000000000005000000000000000aa6bd0000000000000000000400000000000000057de0000000000000000000020000000000000009208b00000000000000000004000000000000000d0caf00000000000000000005
  | 3 => 0x24f49b000000000000000000110000000000000022c462000000000000000000100000000000000021db4b0000000000000000001000000000000000211da50000000000000000000f000000000000001ccf160000000000000000000d000000000000001cdf7d0000000000000000000e0000000000000021a9d10000000000000000000d000000000000001ca9db0000000000000000000d000000000000001cee320000000000000000000f000000000000001be1500000000000000000000c00000000000000208d820000000000000000000f0000000000000020872c0000000000000000000f000000000000001d16a80000000000000000000e000000000000002797d80000000000000000001200000000000000262d5f000000000000000000110000000000000023bb13000000000000000000110000000000000023038e000000000000000000100000000000000023f9a7000000000000000000110000000000000027dbfa000000000000000000110000000000000013e72c0000000000000000000a000000000000001da0e20000000000000000000d0000000000000024b93e000000000000000000110000000000000024fe1100000000000000000010000000000000001eb2080000000000000000000d000000000000001f9fa20000000000000000000d000000000000001b17070000000000000000000c00000000000000242ea500000000000000000010000000000000001f813f0000000000000000000e0000000000000021ce460000000000000000000e0000000000000020cea10000000000000000000e00000000000000207c910000000000000000000f000000000000001be45f0000000000000000000c000000000000001902630000000000000000000c00000000000000248a5900000000000000000011000000000000001bfda80000000000000000000d000000000000001ae0d00000000000000000000e00000000000000224e97000000000000000000100000000000000018d5b40000000000000000000a000000000000001f7fdc0000000000000000000d000000000000001803b40000000000000000000d000000000000001d9c480000000000000000000e000000000000001f73eb0000000000000000000e
  | 4 => 0x74b23a00000000000000000035000000000000006ef1eb00000000000000000033000000000000007096050000000000000000003300000000000000731bb00000000000000000003600000000000000770554000000000000000000380000000000000071ad1000000000000000000035000000000000006b61ba000000000000000000320000000000000075f62600000000000000000036000000000000006bdfd000000000000000000034000000000000006c1fc700000000000000000032000000000000006f09b10000000000000000003400000000000000741cc400000000000000000035000000000000007e11ef0000000000000000003600000000000000746966000000000000000000340000000000000076f922000000000000000000350000000000000067e3e00000000000000000003100000000000000738ddd00000000000000000034000000000000006c086c0000000000000000003000000000000000756198000000000000000000350000000000000076ed0b000000000000000000370000000000000072d8a5000000000000000000340000000000000068a1f500000000000000000030000000000000006c66e400000000000000000032000000000000007245b8000000000000000000360000000000000065cfd6000000000000000000300000000000000075690a0000000000000000003600000000000000752b1300000000000000000033000000000000007f294c0000000000000000003a0000000000000068b82600000000000000000031000000000000006d90dd0000000000000000003300000000000000798e9a00000000000000000036000000000000007a385d00000000000000000036000000000000006e47c2000000000000000000320000000000000072550800000000000000000034000000000000006eed4a000000000000000000340000000000000070086b00000000000000000034000000000000007976d40000000000000000003700000000000000763f7a0000000000000000003700000000000000723a0600000000000000000035000000000000007831bf00000000000000000036000000000000007b8c2a0000000000000000003700000000000000738dd700000000000000000033
  | 5 => 0x198c7e6000000000000000000b8000000000000018fd3d0000000000000000000b900000000000001936721000000000000000000b900000000000001856c22000000000000000000b300000000000001975c36000000000000000000b8000000000000018c86f3000000000000000000b900000000000001894107000000000000000000b700000000000001a896b1000000000000000000c0000000000000018ff27d000000000000000000b90000000000000196d7cf000000000000000000bb000000000000018ba197000000000000000000b700000000000001836895000000000000000000b30000000000000192ceec000000000000000000b6000000000000018b6d38000000000000000000b50000000000000195a5cb000000000000000000b6000000000000018dd6c0000000000000000000b7000000000000018b4b40000000000000000000b9000000000000018b1fcb000000000000000000b500000000000001870766000000000000000000b500000000000001918248000000000000000000ba000000000000018dc2e8000000000000000000b6000000000000019001f5000000000000000000b70000000000000197a033000000000000000000b8000000000000018b49c8000000000000000000b600000000000001990563000000000000000000bd0000000000000184a158000000000000000000b1000000000000018cf6c1000000000000000000b6000000000000019556b7000000000000000000b70000000000000190d3f3000000000000000000b90000000000000199154f000000000000000000bc0000000000000193ae55000000000000000000b700000000000001857128000000000000000000b4000000000000019e5428000000000000000000be00000000000001919a45000000000000000000b600000000000001823853000000000000000000b5000000000000018f7fa5000000000000000000b800000000000001909ae0000000000000000000b7000000000000019bbedb000000000000000000bb0000000000000196d6b7000000000000000000ba0000000000000192294d000000000000000000b800000000000001846ace000000000000000000b200000000000001988f6f000000000000000000bc
  | 6 => 0x563fd070000000000000000027b000000000000057442010000000000000000027e000000000000056701f900000000000000000279000000000000057313ea000000000000000002830000000000000561e31c00000000000000000277000000000000057038b70000000000000000027c000000000000056a7a560000000000000000027a000000000000055a73c900000000000000000272000000000000056c46590000000000000000027c000000000000056c9bc90000000000000000027d000000000000056833490000000000000000027b000000000000055720ac000000000000000002790000000000000563115d0000000000000000027a0000000000000574d56c0000000000000000028200000000000005709c9a0000000000000000027c000000000000055b8df900000000000000000277000000000000056cf4c40000000000000000027e0000000000000562a6f40000000000000000027b000000000000056436770000000000000000027b00000000000005648d5d0000000000000000027900000000000005690d370000000000000000027e0000000000000577705700000000000000000283000000000000056d07e30000000000000000027c000000000000055a92020000000000000000027a000000000000056419790000000000000000027a000000000000056e4a1200000000000000000280000000000000056111b400000000000000000278000000000000056dc0e50000000000000000027c000000000000056eaf300000000000000000027d0000000000000570b9f20000000000000000027e000000000000056b28b90000000000000000027b0000000000000560de0d0000000000000000027d000000000000056ce8f10000000000000000027d000000000000057337270000000000000000027d00000000000005696c390000000000000000027e00000000000005692c3e0000000000000000027d0000000000000561df6e0000000000000000027a000000000000056010fb0000000000000000027400000000000005598d860000000000000000027800000000000005678ba30000000000000000027c000000000000056fe76f0000000000000000027e0000000000000566af0d00000000000000000279
  | 7 => 0x12b30e7b0000000000000000089800000000000012c27a660000000000000000089d00000000000012d561aa000000000000000008a100000000000012cbb5470000000000000000089e00000000000012c465750000000000000000089d00000000000012ba0e100000000000000000089c00000000000012cb88f6000000000000000008a100000000000012c444590000000000000000089e00000000000012cc71d20000000000000000089c00000000000012d091d6000000000000000008a000000000000012baf9da0000000000000000089c00000000000012bed1b70000000000000000089d00000000000012cb925e0000000000000000089f00000000000012c31b150000000000000000089c00000000000012d85bce000000000000000008a000000000000012c865a4000000000000000008a100000000000012cc1d460000000000000000089f00000000000012c59a890000000000000000089d00000000000012d2b5b7000000000000000008a400000000000012c2175a0000000000000000089d00000000000012bd92a90000000000000000089b00000000000012d078450000000000000000089d00000000000012d7efae000000000000000008a000000000000012db056c000000000000000008a800000000000012c3700d0000000000000000089b00000000000012c0ecb1000000000000000008a000000000000012d4d0fa000000000000000008a300000000000012c5218a0000000000000000089c00000000000012d52a160000000000000000089e00000000000012d197fa0000000000000000089e00000000000012b6640d0000000000000000089600000000000012d515de000000000000000008a200000000000012c234c90000000000000000089d00000000000012c845890000000000000000089f00000000000012b1714d0000000000000000089900000000000012d130fa000000000000000008a000000000000012c844dc000000000000000008a000000000000012c4bf730000000000000000089f00000000000012ba7b2f0000000000000000089d00000000000012c6b8a10000000000000000089b00000000000012c48e560000000000000000089e00000000000012b7195b00000000000000000895
  | 8 => 0x4156d7c500000000000000001df70000000000004137a2b400000000000000001df10000000000004159f01c00000000000000001df50000000000004149ebf800000000000000001df5000000000000415926d400000000000000001df90000000000004148ee9b00000000000000001df9000000000000415d881200000000000000001df9000000000000414d03c400000000000000001df9000000000000414ef80c00000000000000001df4000000000000415bbea600000000000000001df7000000000000415cca2400000000000000001dfe000000000000415b6fe900000000000000001dfd000000000000415375d500000000000000001df500000000000041588f6900000000000000001df60000000000004159db2d00000000000000001df9000000000000414828bd00000000000000001df6000000000000414307f800000000000000001df300000000000041573a5400000000000000001dfc0000000000004143052a00000000000000001df1000000000000415ab42200000000000000001dfb00000000000041376f5600000000000000001def0000000000004155cbb000000000000000001df6000000000000414b860b00000000000000001df1000000000000413e075400000000000000001dec0000000000004145fbb700000000000000001df30000000000004149fe7d00000000000000001df50000000000004136a00200000000000000001ded0000000000004162021100000000000000001dfd000000000000413264de00000000000000001deb0000000000004154337b00000000000000001dfb0000000000004144194400000000000000001df400000000000041540c5300000000000000001df500000000000041555f2f00000000000000001df70000000000004148849900000000000000001df100000000000041517ed600000000000000001dfc0000000000004139732900000000000000001ded000000000000415a588f00000000000000001df90000000000004152409700000000000000001df70000000000004154364f00000000000000001dfc000000000000415a21ca00000000000000001df9000000000000412eba9d00000000000000001dee00000000000041518cd200000000000000001dff
  | 9 => 0xe31d0a3600000000000000006836000000000000e31a140300000000000000006833000000000000e30b58fb00000000000000006828000000000000e319ac2a00000000000000006837000000000000e317fdbb0000000000000000682a000000000000e308d9c00000000000000000682d000000000000e319c45e0000000000000000682d000000000000e31f672100000000000000006835000000000000e30b51f40000000000000000682c000000000000e31c7ffd00000000000000006831000000000000e3124af500000000000000006829000000000000e31c8ab300000000000000006832000000000000e32e248f00000000000000006838000000000000e2ff290c00000000000000006826000000000000e312adb50000000000000000682a000000000000e321ddb100000000000000006834000000000000e319510300000000000000006834000000000000e32dc6c200000000000000006831000000000000e33267ec0000000000000000683b000000000000e32deee900000000000000006836000000000000e311d95700000000000000006835000000000000e31609420000000000000000682e000000000000e321a2d500000000000000006835000000000000e31d40fd00000000000000006839000000000000e2fdc8be0000000000000000682a000000000000e33ba9f10000000000000000683c000000000000e30c822a00000000000000006832000000000000e32eef4900000000000000006836000000000000e30caad800000000000000006833000000000000e31ba44e0000000000000000682d000000000000e31e023b00000000000000006839000000000000e304db110000000000000000682a000000000000e31bacd60000000000000000682f000000000000e3245d4f00000000000000006836000000000000e313d26e00000000000000006834000000000000e30ad80e00000000000000006831000000000000e30effcd0000000000000000682c000000000000e3118f370000000000000000682f000000000000e2fc5c2900000000000000006829000000000000e32c53c800000000000000006833000000000000e325aa520000000000000000683e000000000000e2f889a50000000000000000682e
  | 10 => 0x315992a3200000000000000016a470000000000031585356600000000000000016a440000000000031589499400000000000000016a410000000000031577741100000000000000016a3b0000000000031595604600000000000000016a470000000000031569fb1100000000000000016a3f0000000000031580232200000000000000016a3a000000000003157be8ac00000000000000016a3c000000000003159c936600000000000000016a4e0000000000031596960500000000000000016a3f000000000003157ce52300000000000000016a3e00000000000315895b6100000000000000016a3e000000000003159c876900000000000000016a43000000000003158ff77b00000000000000016a4800000000000315888bbe00000000000000016a430000000000031560749700000000000000016a320000000000031569006d00000000000000016a380000000000031591d8ad00000000000000016a3c0000000000031599e0aa00000000000000016a3f0000000000031581a00400000000000000016a380000000000031579d0c700000000000000016a3e000000000003157fdedd00000000000000016a3f0000000000031585717e00000000000000016a3e0000000000031591cb1b00000000000000016a46000000000003157d074f00000000000000016a4300000000000315868b4c00000000000000016a3c00000000000315a128ba00000000000000016a46000000000003158836e200000000000000016a360000000000031590ed7100000000000000016a470000000000031575ed0400000000000000016a3a00000000000315783ed100000000000000016a3a000000000003159eddd600000000000000016a4e00000000000315a3d96f00000000000000016a4b0000000000031586080400000000000000016a39000000000003159c918300000000000000016a480000000000031582845c00000000000000016a4600000000000315c0e3c200000000000000016a51000000000003157d2fc900000000000000016a3e00000000000315a10ef900000000000000016a4f000000000003158415c200000000000000016a3700000000000315a74ff800000000000000016a45000000000003158a3dd200000000000000016a42
  | 11 => 0xab8ec45fb0000000000000004eb6300000000000ab8e532d70000000000000004eb6d00000000000ab9082bc70000000000000004eb7700000000000ab8e61b670000000000000004eb6e00000000000ab8fe55080000000000000004eb6a00000000000ab8e1b4cb0000000000000004eb7600000000000ab90e0f650000000000000004eb7900000000000ab8f92f950000000000000004eb6e00000000000ab8f14f950000000000000004eb6b00000000000ab92104380000000000000004eb7c00000000000ab90d86370000000000000004eb7600000000000ab90ec6eb0000000000000004eb7400000000000ab90329000000000000000004eb6e00000000000ab90cbc000000000000000004eb7500000000000ab902b0af0000000000000004eb7800000000000ab8cc66490000000000000004eb6900000000000ab8fe7fc30000000000000004eb8000000000000ab8ffbfa20000000000000004eb7200000000000ab8f836390000000000000004eb6b00000000000ab8faffcd0000000000000004eb7500000000000ab90681c60000000000000004eb7b00000000000ab91009a70000000000000004eb7a00000000000ab929949b0000000000000004eb7b00000000000ab8d73b9e0000000000000004eb6100000000000ab8ec36c00000000000000004eb7500000000000ab8dcee2d0000000000000004eb6700000000000ab902c9040000000000000004eb7000000000000ab8c76cf00000000000000004eb6b00000000000ab8e543d20000000000000004eb6a00000000000ab8ef890b0000000000000004eb7100000000000ab8f9f1040000000000000004eb7600000000000ab8c61c370000000000000004eb5d00000000000ab8fb8d5d0000000000000004eb6900000000000ab8ff94f40000000000000004eb7300000000000ab905b3b80000000000000004eb6e00000000000ab8d6996b0000000000000004eb6600000000000ab8eec7400000000000000004eb6600000000000ab8d22ffd0000000000000004eb6400000000000ab90e7ab40000000000000004eb7300000000000ab8fa055c0000000000000004eb7300000000000ab8fbfe680000000000000004eb6500000000000ab90d0f130000000000000004eb78
  | 12 => 0x25477ce31c00000000000000111ab6000000000025475a1b1600000000000000111ab2000000000025478d56b800000000000000111ab400000000002547899deb00000000000000111ac100000000002547440b5300000000000000111aa3000000000025477e53cd00000000000000111abc0000000000254758353b00000000000000111aa4000000000025477a41fe00000000000000111ab5000000000025477b8fe000000000000000111ab6000000000025476c33a800000000000000111aa60000000000254791a05900000000000000111aba00000000002547861ae300000000000000111ab10000000000254777a33f00000000000000111ab1000000000025475e3d9e00000000000000111aa5000000000025478902d400000000000000111ab90000000000254751c83a00000000000000111ab4000000000025477771e800000000000000111aaf000000000025477bd4e200000000000000111ab100000000002547a5534000000000000000111ac2000000000025479ba22800000000000000111abd0000000000254779768c00000000000000111aad0000000000254775d40a00000000000000111aad00000000002547a2f7e600000000000000111ab60000000000254752bf9b00000000000000111ab10000000000254758cd2b00000000000000111aaa0000000000254793f47e00000000000000111ac5000000000025478bcfbc00000000000000111ab100000000002547915c1600000000000000111ac50000000000254797040e00000000000000111ac30000000000254784f4d200000000000000111ab700000000002547a75eb000000000000000111ac00000000000254772758d00000000000000111abc000000000025477f203400000000000000111ab800000000002547515aea00000000000000111aa70000000000254772910500000000000000111aad00000000002547917cdc00000000000000111abc00000000002547747d4b00000000000000111ab80000000000254789812b00000000000000111ac500000000002547902b8000000000000000111ab10000000000254766e39700000000000000111aae0000000000254788ea1000000000000000111abe00000000002547a773e400000000000000111aba
  | 13 => 0x2253e49f68000000000000001b7a2100000000002253c88911000000000000001b7a1700000000002253d690ff000000000000001b7a1900000000002253bbed12000000000000001b7a0c00000000002253c2e67d000000000000001b7a2300000000002253deccac000000000000001b7a1c00000000002253cdcc4f000000000000001b7a1f00000000002253e0b2c8000000000000001b7a2200000000002253b1987d000000000000001b7a0800000000002253d1e315000000000000001b7a1400000000002253b3a197000000000000001b7a0d00000000002253bb8c6a000000000000001b7a0b00000000002253d18062000000000000001b7a1800000000002253d72a9d000000000000001b7a2300000000002253cb10cb000000000000001b7a1500000000002253ca2274000000000000001b7a1e00000000002253e374ac000000000000001b7a2000000000002253c97873000000000000001b7a1500000000002253ce1815000000000000001b7a0b00000000002253d5da15000000000000001b7a0d00000000002253b7ce93000000000000001b7a1000000000002253bf3abf000000000000001b7a1300000000002253c83020000000000000001b7a0500000000002253d975f2000000000000001b7a2700000000002253d9518c000000000000001b7a2100000000002253ccfcc4000000000000001b7a1100000000002253efa3d4000000000000001b7a1d00000000002253cb5048000000000000001b7a1300000000002253d67d42000000000000001b7a1100000000002253d935f0000000000000001b7a1900000000002253e03b93000000000000001b7a1300000000002253df2b16000000000000001b7a1c00000000002253d8e80a000000000000001b7a1b00000000002253d7ceee000000000000001b7a2600000000002253d6bdef000000000000001b7a1e00000000002253d1d4f6000000000000001b7a1400000000002253eb4d2d000000000000001b7a1f00000000002253d07c93000000000000001b7a1100000000002253dccf6e000000000000001b7a1c00000000002253c93d50000000000000001b7a1500000000002253e8bca4000000000000001b7a1d00000000002253c11384000000000000001b7a09
  | _ => 0
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P43
def branches (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : Nat → Nat → Nat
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
  | 13,_ => a13
  | _,_ => 0
theorem branchEq : load1 = branches (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 42 237568 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 42 237568 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 42 237568 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 42 237568 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 42 237568 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 42 237568 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 42 237568 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 42 237568 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 42 237568 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 42 237568 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 42 237568 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 11 20 = a11 := rfl
theorem saved11 : load1 11 20 = key11.decode 42 237568 (root11.val-1) :=
  (congrFun (congrFun branchEq 11) 20).trans (branch11 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 12 20 = a12 := rfl
theorem saved12 : load1 12 20 = key12.decode 42 237568 (root12.val-1) :=
  (congrFun (congrFun branchEq 12) 20).trans (branch12 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branch13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 13 20 = a13 := rfl
theorem saved13 : load1 13 20 = key13.decode 42 237568 (root13.val-1) :=
  (congrFun (congrFun branchEq 13) 20).trans (branch13 (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) (i : Nat) (hi : 14 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 i 20 = 0 := by
  have : i = (i-14)+14 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 14 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 42 237568 (root0.val-1)) (key1.decode 42 237568 (root1.val-1)) (key2.decode 42 237568 (root2.val-1)) (key3.decode 42 237568 (root3.val-1)) (key4.decode 42 237568 (root4.val-1)) (key5.decode 42 237568 (root5.val-1)) (key6.decode 42 237568 (root6.val-1)) (key7.decode 42 237568 (root7.val-1)) (key8.decode 42 237568 (root8.val-1)) (key9.decode 42 237568 (root9.val-1)) (key10.decode 42 237568 (root10.val-1)) (key11.decode 42 237568 (root11.val-1)) (key12.decode 42 237568 (root12.val-1)) (key13.decode 42 237568 (root13.val-1)) i hi)
end Astra.P43
end
