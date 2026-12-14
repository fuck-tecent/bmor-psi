import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P41
def plan41 : Spec := ⟨41,27,584282,6,0x7080f17261411250d09161f0c020e101e05232822211a12031518041c20130a1d271b190b240601,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (20, 8), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8)]⟩

end Astra.P41
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan41 0 8 := .node 0 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 0) stored0 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored8 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 8))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node8 : Batch plan41 8 16 := .node 8 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 8) stored8 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan41 16 24 := .node 16 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 16) stored16 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored24 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 24))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node24 : Batch plan41 24 32 := .node 24 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 24) stored24 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan41 32 40 := .node 32 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 32) stored32 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored40 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 40))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node40 : Batch plan41 40 48 := .node 40 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 40) stored40 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan41 48 56 := .node 48 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 48) stored48 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored56 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 56))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node56 : Batch plan41 56 60 := .node 56 2 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 56) stored56 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored60 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 60))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node60 : Batch plan41 60 61 := .node 60 0 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 60) stored60 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan41 0 61 :=
  (Batch.join (Batch.join (Batch.join node0 node8) (Batch.join node16 node24)) (Batch.join (Batch.join node32 node40) (Batch.join node48 (Batch.join node56 node60))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored61 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 61))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node61 : Batch plan41 61 69 := .node 61 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 61) stored61 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored69 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 69))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node69 : Batch plan41 69 77 := .node 69 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 69) stored69 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored77 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 77))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node77 : Batch plan41 77 85 := .node 77 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 77) stored77 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored85 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 85))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node85 : Batch plan41 85 93 := .node 85 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 85) stored85 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored93 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 93))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node93 : Batch plan41 93 101 := .node 93 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 93) stored93 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored101 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 101))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node101 : Batch plan41 101 109 := .node 101 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 101) stored101 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored109 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 109))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node109 : Batch plan41 109 117 := .node 109 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 109) stored109 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored117 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 117))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node117 : Batch plan41 117 121 := .node 117 2 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 117) stored117 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored121 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 121))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node121 : Batch plan41 121 122 := .node 121 0 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 121) stored121 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan41 61 122 :=
  (Batch.join (Batch.join (Batch.join node61 node69) (Batch.join node77 node85)) (Batch.join (Batch.join node93 node101) (Batch.join node109 (Batch.join node117 node121))))
end Astra.P41
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored122 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 122))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node122 : Batch plan41 122 130 := .node 122 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 122) stored122 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored130 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 130))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node130 : Batch plan41 130 138 := .node 130 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 130) stored130 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored138 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 138))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node138 : Batch plan41 138 146 := .node 138 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 138) stored138 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored146 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 146))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node146 : Batch plan41 146 154 := .node 146 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 146) stored146 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored154 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 154))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node154 : Batch plan41 154 162 := .node 154 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 154) stored154 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored162 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 162))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node162 : Batch plan41 162 170 := .node 162 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 162) stored162 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored170 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 170))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node170 : Batch plan41 170 178 := .node 170 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 170) stored170 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored178 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 178))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node178 : Batch plan41 178 182 := .node 178 2 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 178) stored178 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored182 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 182))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node182 : Batch plan41 182 183 := .node 182 0 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 182) stored182 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan41 122 183 :=
  (Batch.join (Batch.join (Batch.join node122 node130) (Batch.join node138 node146)) (Batch.join (Batch.join node154 node162) (Batch.join node170 (Batch.join node178 node182))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored183 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 183))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node183 : Batch plan41 183 191 := .node 183 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 183) stored183 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored191 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 191))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node191 : Batch plan41 191 199 := .node 191 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 191) stored191 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored199 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 199))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node199 : Batch plan41 199 207 := .node 199 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 199) stored199 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored207 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 207))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node207 : Batch plan41 207 215 := .node 207 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 207) stored207 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored215 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 215))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node215 : Batch plan41 215 223 := .node 215 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 215) stored215 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored223 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 223))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node223 : Batch plan41 223 231 := .node 223 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 223) stored223 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored231 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 231))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node231 : Batch plan41 231 239 := .node 231 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 231) stored231 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored239 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 239))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node239 : Batch plan41 239 243 := .node 239 2 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 239) stored239 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored243 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 243))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node243 : Batch plan41 243 244 := .node 243 0 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 243) stored243 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan41 183 244 :=
  (Batch.join (Batch.join (Batch.join node183 node191) (Batch.join node199 node207)) (Batch.join (Batch.join node215 node223) (Batch.join node231 (Batch.join node239 node243))))
end Astra.P41
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored244 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 244))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node244 : Batch plan41 244 252 := .node 244 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 244) stored244 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored252 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 252))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node252 : Batch plan41 252 260 := .node 252 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 252) stored252 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored260 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 260))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node260 : Batch plan41 260 268 := .node 260 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 260) stored260 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored268 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 268))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node268 : Batch plan41 268 276 := .node 268 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 268) stored268 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored276 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 276))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node276 : Batch plan41 276 284 := .node 276 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 276) stored276 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored284 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 284))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node284 : Batch plan41 284 292 := .node 284 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 284) stored284 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored292 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 292))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node292 : Batch plan41 292 300 := .node 292 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 292) stored292 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored300 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 300))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node300 : Batch plan41 300 304 := .node 300 2 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 300) stored300 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored304 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 304))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node304 : Batch plan41 304 305 := .node 304 0 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 304) stored304 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan41 244 305 :=
  (Batch.join (Batch.join (Batch.join node244 node252) (Batch.join node260 node268)) (Batch.join (Batch.join node276 node284) (Batch.join node292 (Batch.join node300 node304))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored305 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 305))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node305 : Batch plan41 305 313 := .node 305 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 305) stored305 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored313 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 313))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node313 : Batch plan41 313 321 := .node 313 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 313) stored313 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored321 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 321))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node321 : Batch plan41 321 329 := .node 321 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 321) stored321 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored329 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 329))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node329 : Batch plan41 329 337 := .node 329 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 329) stored329 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored337 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 337))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node337 : Batch plan41 337 345 := .node 337 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 337) stored337 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored345 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 345))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node345 : Batch plan41 345 353 := .node 345 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 345) stored345 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored353 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 353))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node353 : Batch plan41 353 361 := .node 353 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 353) stored353 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored361 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 361))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node361 : Batch plan41 361 365 := .node 361 2 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 361) stored361 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored365 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 365))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node365 : Batch plan41 365 366 := .node 365 0 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 365) stored365 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan41 305 366 :=
  (Batch.join (Batch.join (Batch.join node305 node313) (Batch.join node321 node329)) (Batch.join (Batch.join node337 node345) (Batch.join node353 (Batch.join node361 node365))))
end Astra.P41
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored366 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 366))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node366 : Batch plan41 366 374 := .node 366 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 366) stored366 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored374 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 374))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node374 : Batch plan41 374 382 := .node 374 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 374) stored374 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored382 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 382))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node382 : Batch plan41 382 390 := .node 382 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 382) stored382 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored390 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 390))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node390 : Batch plan41 390 398 := .node 390 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 390) stored390 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored398 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 398))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node398 : Batch plan41 398 406 := .node 398 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 398) stored398 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored406 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 406))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node406 : Batch plan41 406 414 := .node 406 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 406) stored406 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored414 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 414))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node414 : Batch plan41 414 422 := .node 414 3 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan41 3 414) stored414 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored422 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 422))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node422 : Batch plan41 422 426 := .node 422 2 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan41 2 422) stored422 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored426 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 426))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node426 : Batch plan41 426 427 := .node 426 0 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan41 0 426) stored426 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan41 366 427 :=
  (Batch.join (Batch.join (Batch.join node366 node374) (Batch.join node382 node390)) (Batch.join (Batch.join node398 node406) (Batch.join node414 (Batch.join node422 node426))))
end Astra.P41
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored427 := held (ensure (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 427))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node427 : Batch plan41 427 435 := .node 427 3 (liftChecked (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 427) stored427 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored435 := held (ensure (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 435))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node435 : Batch plan41 435 443 := .node 435 3 (liftChecked (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 435) stored435 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored443 := held (ensure (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 443))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node443 : Batch plan41 443 451 := .node 443 3 (liftChecked (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 443) stored443 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored451 := held (ensure (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 451))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node451 : Batch plan41 451 459 := .node 451 3 (liftChecked (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 451) stored451 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored459 := held (ensure (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 459))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node459 : Batch plan41 459 467 := .node 459 3 (liftChecked (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 459) stored459 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored467 := held (ensure (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 467))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node467 : Batch plan41 467 475 := .node 467 3 (liftChecked (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 467) stored467 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored475 := held (ensure (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 475))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node475 : Batch plan41 475 483 := .node 475 3 (liftChecked (Archive.down8 1310720 4) (Archive.up8 1310720 4) (actual plan41 3 475) stored475 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored483 := held (ensure (Archive.down8 655360 4) (Archive.up8 655360 4) (actual plan41 2 483))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node483 : Batch plan41 483 487 := .node 483 2 (liftChecked (Archive.down8 655360 4) (Archive.up8 655360 4) (actual plan41 2 483) stored483 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored487 := held (ensure (Archive.down8 163840 4) (Archive.up8 163840 4) (actual plan41 0 487))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node487 : Batch plan41 487 488 := .node 487 0 (liftChecked (Archive.down8 163840 4) (Archive.up8 163840 4) (actual plan41 0 487) stored487 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan41 427 488 :=
  (Batch.join (Batch.join (Batch.join node427 node435) (Batch.join node443 node451)) (Batch.join (Batch.join node459 node467) (Batch.join node475 (Batch.join node483 node487))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored488 := held (ensure (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 488))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node488 : Batch plan41 488 496 := .node 488 3 (liftChecked (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 488) stored488 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored496 := held (ensure (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 496))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node496 : Batch plan41 496 504 := .node 496 3 (liftChecked (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 496) stored496 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored504 := held (ensure (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 504))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node504 : Batch plan41 504 512 := .node 504 3 (liftChecked (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 504) stored504 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored512 := held (ensure (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 512))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node512 : Batch plan41 512 520 := .node 512 3 (liftChecked (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 512) stored512 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored520 := held (ensure (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 520))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node520 : Batch plan41 520 528 := .node 520 3 (liftChecked (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 520) stored520 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored528 := held (ensure (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 528))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node528 : Batch plan41 528 536 := .node 528 3 (liftChecked (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 528) stored528 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored536 := held (ensure (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 536))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node536 : Batch plan41 536 544 := .node 536 3 (liftChecked (Archive.down8 1310720 2) (Archive.up8 1310720 2) (actual plan41 3 536) stored536 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored544 := held (ensure (Archive.down8 655360 2) (Archive.up8 655360 2) (actual plan41 2 544))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node544 : Batch plan41 544 548 := .node 544 2 (liftChecked (Archive.down8 655360 2) (Archive.up8 655360 2) (actual plan41 2 544) stored544 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored548 := held (ensure (Archive.down8 163840 2) (Archive.up8 163840 2) (actual plan41 0 548))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node548 : Batch plan41 548 549 := .node 548 0 (liftChecked (Archive.down8 163840 2) (Archive.up8 163840 2) (actual plan41 0 548) stored548 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan41 488 549 :=
  (Batch.join (Batch.join (Batch.join node488 node496) (Batch.join node504 node512)) (Batch.join (Batch.join node520 node528) (Batch.join node536 (Batch.join node544 node548))))
end Astra.P41
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node549 : Batch plan41 549 557 := .node 549 3 (held (actual plan41 3 549))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node557 : Batch plan41 557 565 := .node 557 3 (held (actual plan41 3 557))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node565 : Batch plan41 565 573 := .node 565 3 (held (actual plan41 3 565))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node573 : Batch plan41 573 581 := .node 573 3 (held (actual plan41 3 573))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node581 : Batch plan41 581 589 := .node 581 3 (held (actual plan41 3 581))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node589 : Batch plan41 589 593 := .node 589 2 (held (actual plan41 2 589))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node593 : Batch plan41 593 597 := .node 593 2 (held (actual plan41 2 593))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node597 : Batch plan41 597 601 := .node 597 2 (held (actual plan41 2 597))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node601 : Batch plan41 601 605 := .node 601 2 (held (actual plan41 2 601))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node605 : Batch plan41 605 609 := .node 605 2 (held (actual plan41 2 605))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node609 : Batch plan41 609 610 := .node 609 0 (held (actual plan41 0 609))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan41 549 610 :=
  (Batch.join (Batch.join (Batch.join node549 node557) (Batch.join node565 (Batch.join node573 node581))) (Batch.join (Batch.join node589 (Batch.join node593 node597)) (Batch.join node601 (Batch.join node605 node609))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node610 : Batch plan41 610 614 := .node 610 2 (held (actual plan41 2 610))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node614 : Batch plan41 614 618 := .node 614 2 (held (actual plan41 2 614))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node618 : Batch plan41 618 620 := .node 618 1 (held (actual plan41 1 618))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node620 : Batch plan41 620 622 := .node 620 1 (held (actual plan41 1 620))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node622 : Batch plan41 622 624 := .node 622 1 (held (actual plan41 1 622))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node624 : Batch plan41 624 626 := .node 624 1 (held (actual plan41 1 624))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node626 : Batch plan41 626 628 := .node 626 1 (held (actual plan41 1 626))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node628 : Batch plan41 628 630 := .node 628 1 (held (actual plan41 1 628))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node630 : Batch plan41 630 632 := .node 630 1 (held (actual plan41 1 630))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node632 : Batch plan41 632 634 := .node 632 1 (held (actual plan41 1 632))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node634 : Batch plan41 634 636 := .node 634 1 (held (actual plan41 1 634))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node636 : Batch plan41 636 638 := .node 636 1 (held (actual plan41 1 636))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node638 : Batch plan41 638 640 := .node 638 1 (held (actual plan41 1 638))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node640 : Batch plan41 640 642 := .node 640 1 (held (actual plan41 1 640))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node642 : Batch plan41 642 644 := .node 642 1 (held (actual plan41 1 642))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node644 : Batch plan41 644 652 := .node 644 3 (held (actual plan41 3 644))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node652 : Batch plan41 652 660 := .node 652 3 (held (actual plan41 3 652))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node660 : Batch plan41 660 668 := .node 660 3 (held (actual plan41 3 660))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node668 : Batch plan41 668 670 := .node 668 1 (held (actual plan41 1 668))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node670 : Batch plan41 670 671 := .node 670 0 (held (actual plan41 0 670))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan41 610 671 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node610 node614) (Batch.join node618 (Batch.join node620 node622))) (Batch.join (Batch.join node624 node626) (Batch.join node628 (Batch.join node630 node632)))) (Batch.join (Batch.join (Batch.join node634 node636) (Batch.join node638 (Batch.join node640 node642))) (Batch.join (Batch.join node644 node652) (Batch.join node660 (Batch.join node668 node670)))))
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P41
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 61 0 plate0
  | 1 => panel 61 1 plate1
  | 2 => panel 61 2 plate2
  | 3 => panel 61 3 plate3
  | 4 => panel 61 4 plate4
  | 5 => panel 61 5 plate5
  | 6 => panel 61 6 plate6
  | 7 => panel 61 7 plate7
  | 8 => panel 61 8 plate8
  | 9 => panel 61 9 plate9
  | 10 => panel 61 10 plate10
  | _ => fun _ => 0
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P41
def fee1 : Nat → Nat
  | 0 => 34
  | 1 => 133
  | 2 => 593
  | 3 => 3107
  | 4 => 15558
  | 5 => 77460
  | 6 => 386959
  | 7 => 1933095
  | 8 => 9655216
  | 9 => 48225763
  | 10 => 84795733
  | _ => 0
def key0 : Codec := ⟨1,20,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 40 249856 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,20,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 40 249856 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,20,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 40 249856 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,20,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 40 249856 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,20,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 40 249856 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,20,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 40 249856 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,20,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 40 249856 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨2,10,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 40 249856 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 40 249856 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 40 249856 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 40 249856 (fee1 10) key10 (source 10 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 40 249856 (root0.val-1)
  | 1,_ => key1.decode 40 249856 (root1.val-1)
  | 2,_ => key2.decode 40 249856 (root2.val-1)
  | 3,_ => key3.decode 40 249856 (root3.val-1)
  | 4,_ => key4.decode 40 249856 (root4.val-1)
  | 5,_ => key5.decode 40 249856 (root5.val-1)
  | 6,_ => key6.decode 40 249856 (root6.val-1)
  | 7,_ => key7.decode 40 249856 (root7.val-1)
  | 8,_ => key8.decode 40 249856 (root8.val-1)
  | 9,_ => key9.decode 40 249856 (root9.val-1)
  | 10,_ => key10.decode 40 249856 (root10.val-1)
  | _,_ => 0
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P41
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P41
def initialValues : Nat → Nat
  | 0 => 0x1b96b000000000000000000010000000000000002a3fd0000000000000000000100000000000000054f1400000000000000000002000000000000000000000000000000000000000000000000000000017118000000000000000000010000000000000000d430000000000000000000010000000000000003682c000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034cbd00000000000000000001000000000000000000000000000000000000000000000000000000024a4c0000000000000000000100000000000000007ee10000000000000000000100000000000000000000000000000000000000010000000000000002bf2a000000000000000000010000000000000002c7f5000000000000000000010000000000000001304e0000000000000000000100000000000000000000000000000000000000000000000000000003a1b4000000000000000000010000000000000003289c00000000000000000001000000000000000311da0000000000000000000100000000000000039b93000000000000000000010000000000000003ff3c000000000000000000020000000000000000bff5000000000000000000010000000000000003375200000000000000000001000000000000000212120000000000000000000100000000000000000000000000000000000000000000000000000002912c000000000000000000010000000000000002fa350000000000000000000100000000000000014129000000000000000000010000000000000002062c00000000000000000001000000000000000000000000000000000000000000000000000000038f200000000000000000000100000000000000000000000000000000000000000000000000000005bd3b000000000000000000020000000000000002293000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fb350000000000000000000200000000000000018f1000000000000000000001
  | 1 => 0x8d18b000000000000000000030000000000000008fdb1000000000000000000030000000000000000000000000000000000000000000000000000000531b4000000000000000000030000000000000008be8c00000000000000000003000000000000000599b5000000000000000000030000000000000008adb0000000000000000000040000000000000007a11b000000000000000000030000000000000008fd45000000000000000000030000000000000009474300000000000000000004000000000000000658a5000000000000000000030000000000000006f428000000000000000000040000000000000004a6cd000000000000000000020000000000000005cc5100000000000000000002000000000000000752e0000000000000000000030000000000000007bb080000000000000000000300000000000000093dac00000000000000000004000000000000000963fb00000000000000000004000000000000000d9ffc0000000000000000000500000000000000071792000000000000000000030000000000000003d81900000000000000000002000000000000000772a600000000000000000003000000000000000a9c35000000000000000000040000000000000003327c00000000000000000002000000000000000d037b00000000000000000005000000000000000585e800000000000000000003000000000000000a9d3c00000000000000000005000000000000000a2366000000000000000000040000000000000009b9d90000000000000000000500000000000000073e49000000000000000000030000000000000009c2ac000000000000000000040000000000000006b04800000000000000000003000000000000000778c000000000000000000003000000000000000c4a9d000000000000000000050000000000000008a71d000000000000000000030000000000000007d3cd00000000000000000004000000000000000409b500000000000000000003000000000000000b38150000000000000000000500000000000000063e8e0000000000000000000300000000000000061b8800000000000000000002
  | 2 => 0x26a5f300000000000000000011000000000000002c4ded000000000000000000120000000000000019ae6e0000000000000000000d000000000000002ec4590000000000000000001200000000000000262de50000000000000000000f000000000000002ab5790000000000000000001200000000000000241a6f0000000000000000000d000000000000001fbf530000000000000000000d0000000000000026805c0000000000000000000f000000000000002561390000000000000000000f00000000000000264878000000000000000000100000000000000028e31600000000000000000010000000000000002478a90000000000000000001000000000000000207a850000000000000000000e0000000000000025318500000000000000000010000000000000002347c50000000000000000000e000000000000002731fb0000000000000000000f0000000000000023cd6c00000000000000000010000000000000001cf90a0000000000000000000c0000000000000024e3f60000000000000000000f0000000000000029a1bd00000000000000000010000000000000002802c3000000000000000000100000000000000022a42c0000000000000000000f000000000000001fcb250000000000000000000e000000000000002b3c4e00000000000000000010000000000000001e3ca80000000000000000000d0000000000000021877a0000000000000000000e000000000000001ff3170000000000000000000e0000000000000020474e0000000000000000000f00000000000000232cc40000000000000000000e0000000000000023351c0000000000000000000f0000000000000020c33b0000000000000000000d000000000000002406830000000000000000000f000000000000002150030000000000000000000e000000000000001ebd970000000000000000000d000000000000001a98040000000000000000000c000000000000002718b200000000000000000010000000000000001c67720000000000000000000c0000000000000023cf930000000000000000000f00000000000000276b3d00000000000000000010
  | 3 => 0xba93180000000000000000004c00000000000000bd03dd0000000000000000004e00000000000000b3432f0000000000000000004b00000000000000c0d83e0000000000000000004f00000000000000b4ab540000000000000000004c00000000000000b844de0000000000000000004d00000000000000bf7c940000000000000000004f00000000000000c5ecbd0000000000000000005200000000000000b681c10000000000000000004e00000000000000be57480000000000000000005000000000000000c2d57d0000000000000000004f00000000000000bd79070000000000000000005000000000000000bb021a0000000000000000004f00000000000000c2a3bf0000000000000000005000000000000000b379f70000000000000000004c00000000000000ba81fe0000000000000000004d00000000000000c838930000000000000000005200000000000000bf9b620000000000000000005000000000000000b8d43f0000000000000000004c00000000000000b07d520000000000000000004a00000000000000be96f20000000000000000005000000000000000b33ace0000000000000000004a00000000000000b3f6a10000000000000000004d00000000000000aee05b0000000000000000004a00000000000000b998a20000000000000000004c00000000000000c307490000000000000000005000000000000000b3cf930000000000000000004b00000000000000c397fb0000000000000000005000000000000000b87bda0000000000000000004c00000000000000b63f5f0000000000000000004c00000000000000b8660b0000000000000000004c00000000000000bded610000000000000000004e00000000000000b5d6370000000000000000004c00000000000000b050230000000000000000004c00000000000000c25e240000000000000000004f00000000000000be645b0000000000000000005100000000000000b932880000000000000000004c00000000000000bbbf720000000000000000004f00000000000000b9447d0000000000000000004e00000000000000b61b310000000000000000004d
  | 4 => 0x3a6edac0000000000000000018500000000000003aab74300000000000000000187000000000000039af9240000000000000000018400000000000003a28fc60000000000000000018600000000000003a02c4e000000000000000001870000000000000395d30d0000000000000000017f000000000000039e191b0000000000000000018400000000000003a36c3d0000000000000000018300000000000003a5cfc70000000000000000018500000000000003a5d4870000000000000000018400000000000003a40d560000000000000000018400000000000003a28110000000000000000001860000000000000397584000000000000000000181000000000000039686550000000000000000017f000000000000039583bd000000000000000001840000000000000397bae30000000000000000018400000000000003a7e0220000000000000000018400000000000003a366af0000000000000000018200000000000003b351320000000000000000018a00000000000003b3f4330000000000000000018b00000000000003ab41280000000000000000018600000000000003a5ea940000000000000000018400000000000003b11b470000000000000000018d00000000000003a310720000000000000000018700000000000003a394b30000000000000000018500000000000003a55b7d0000000000000000018400000000000003a9f3220000000000000000018700000000000003a53380000000000000000001850000000000000397693d000000000000000001840000000000000396b4c50000000000000000018100000000000003955f7a0000000000000000018000000000000003a939d80000000000000000018600000000000003a2406b0000000000000000018600000000000003a5789100000000000000000189000000000000039a78820000000000000000018000000000000003a49b510000000000000000018500000000000003a0f51d0000000000000000018300000000000003b8610500000000000000000189000000000000039fa9bf0000000000000000018400000000000003b1c0b60000000000000000018b
  | 5 => 0x12126b6c0000000000000000078a000000000000121f33750000000000000000078f00000000000012181a780000000000000000078e000000000000121dcf750000000000000000078f0000000000001225c87300000000000000000790000000000000121bea40000000000000000007920000000000001229edcb0000000000000000079500000000000012112fb20000000000000000078a0000000000001235035900000000000000000793000000000000121af27a0000000000000000078f0000000000001226c58100000000000000000791000000000000121efa650000000000000000078d000000000000122c12a500000000000000000794000000000000120e1c650000000000000000078b0000000000001212cb7500000000000000000793000000000000121da9d60000000000000000079000000000000012249cd30000000000000000078f0000000000001227fbf20000000000000000079100000000000012204c4a0000000000000000078d00000000000012093e8900000000000000000785000000000000121f9bf90000000000000000078e0000000000001221d6e300000000000000000791000000000000121b6ee10000000000000000078e0000000000001217c65a000000000000000007900000000000001213ad7f0000000000000000078c00000000000012186b8a00000000000000000790000000000000121ea925000000000000000007900000000000001220410400000000000000000793000000000000121a6fcb0000000000000000079200000000000012247dfb000000000000000007940000000000001234c1ba0000000000000000079e0000000000001220e2230000000000000000079100000000000012355ac7000000000000000007950000000000001239a1090000000000000000079b000000000000122923810000000000000000079600000000000012185af300000000000000000792000000000000121cdfa30000000000000000078f00000000000012166c2c0000000000000000078d00000000000012295d0d0000000000000000079500000000000012206f900000000000000000078f
  | 6 => 0x5a8d6031000000000000000025cb0000000000005a9929d2000000000000000025cd0000000000005a9ab925000000000000000025ce0000000000005a956276000000000000000025cb0000000000005a7c012e000000000000000025c40000000000005a8477db000000000000000025ca0000000000005a8d6bc9000000000000000025c60000000000005a8c65e4000000000000000025cc0000000000005a98e7b9000000000000000025c40000000000005a91453f000000000000000025ce0000000000005aa2d96d000000000000000025cc0000000000005a7a264b000000000000000025c10000000000005a9ae982000000000000000025cd0000000000005a98bde1000000000000000025ce0000000000005a956b15000000000000000025d00000000000005a98ac47000000000000000025c90000000000005a8113c7000000000000000025c70000000000005a8e41a6000000000000000025ca0000000000005aa83c9e000000000000000025ce0000000000005a912cb8000000000000000025cc0000000000005aa40b85000000000000000025d20000000000005a829c23000000000000000025c70000000000005a93b4c0000000000000000025cb0000000000005aa34a31000000000000000025ce0000000000005a8be0d0000000000000000025cb0000000000005aa0398c000000000000000025d10000000000005a81553d000000000000000025c60000000000005a86813b000000000000000025c70000000000005a7b617a000000000000000025c80000000000005aa35e86000000000000000025d10000000000005a657005000000000000000025ba0000000000005a9f71d3000000000000000025ce0000000000005a859675000000000000000025c00000000000005a98a39c000000000000000025ca0000000000005a7ae38e000000000000000025bf0000000000005a9b0bf9000000000000000025cd0000000000005a8cebf3000000000000000025ca0000000000005a91bbba000000000000000025cd0000000000005a9864bd000000000000000025cb0000000000005a94d03d000000000000000025cc
  | 7 => 0x1c4664c0d0000000000000000bcc8000000000001c449897c0000000000000000bcbe000000000001c4668c410000000000000000bcc4000000000001c478ab250000000000000000bcca000000000001c48aede70000000000000000bcdb000000000001c4795fdc0000000000000000bccc000000000001c465697c0000000000000000bcc7000000000001c44fad100000000000000000bcc1000000000001c466f3f60000000000000000bcca000000000001c484da290000000000000000bccd000000000001c45b731a0000000000000000bcc5000000000001c4575b7b0000000000000000bccb000000000001c4916c680000000000000000bcd5000000000001c45cbdba0000000000000000bcc3000000000001c45614ea0000000000000000bcc4000000000001c4858cab0000000000000000bcd0000000000001c45809960000000000000000bcca000000000001c4572b890000000000000000bcc3000000000001c485570b0000000000000000bcc9000000000001c45cf5170000000000000000bcc7000000000001c4597adc0000000000000000bcc4000000000001c45240b00000000000000000bcc4000000000001c468fa960000000000000000bcc8000000000001c46672020000000000000000bcc4000000000001c47de5fb0000000000000000bccd000000000001c467e1480000000000000000bcc2000000000001c46259810000000000000000bcc8000000000001c46f017a0000000000000000bcc9000000000001c465b1330000000000000000bcca000000000001c4658fb20000000000000000bcc1000000000001c45419550000000000000000bcc4000000000001c47b45440000000000000000bcc8000000000001c47873270000000000000000bccd000000000001c47796e30000000000000000bcc9000000000001c45b7dea0000000000000000bcc3000000000001c4642f220000000000000000bcc2000000000001c4654cde0000000000000000bcc8000000000001c45c38280000000000000000bcc1000000000001c450fc3d0000000000000000bcbc000000000001c47536e20000000000000000bcc9
  | 8 => 0x8d3b7098e0000000000000003aee7000000000008d39285fe0000000000000003aee6000000000008d3ad57ac0000000000000003aee8000000000008d3904b020000000000000003aede000000000008d39a0b220000000000000003aedc000000000008d38a6a200000000000000003aed9000000000008d39460aa0000000000000003aee6000000000008d3a7a13d0000000000000003aeec000000000008d39ac38b0000000000000003aee5000000000008d3ab20850000000000000003aedf000000000008d39cf5370000000000000003aeea000000000008d37c4c1c0000000000000003aedd000000000008d39c46530000000000000003aedb000000000008d38b6f060000000000000003aee0000000000008d3d27c1b0000000000000003aef7000000000008d38712040000000000000003aeda000000000008d3cfa8340000000000000003aef6000000000008d38b97be0000000000000003aee2000000000008d39ecfef0000000000000003aede000000000008d3aaeec90000000000000003aee9000000000008d39b7f010000000000000003aee6000000000008d38242000000000000000003aee0000000000008d3a8723e0000000000000003aee7000000000008d3811d1a0000000000000003aee1000000000008d397ab860000000000000003aed9000000000008d3b586880000000000000003aeec000000000008d3b0eb370000000000000003aeea000000000008d38005f80000000000000003aee1000000000008d3a03cc90000000000000003aee4000000000008d397c4550000000000000003aedf000000000008d3827df90000000000000003aee1000000000008d3a7dab80000000000000003aee7000000000008d3a4f6430000000000000003aedf000000000008d3ad06f50000000000000003aee2000000000008d3bf104b0000000000000003aef1000000000008d3b1da9a0000000000000003aeec000000000008d38fb6770000000000000003aede000000000008d3a635880000000000000003aee8000000000008d3b2d5590000000000000003aeee000000000008d3a5cfd20000000000000003aee5
  | 9 => 0x2c165f856c0000000000000012658800000000002c166790e40000000000000012658f00000000002c1680b0a00000000000000012659900000000002c163fb8eb0000000000000012658500000000002c163c41160000000000000012658500000000002c166582d80000000000000012659000000000002c1651b3870000000000000012658c00000000002c1666dcd80000000000000012658b00000000002c168073b00000000000000012659300000000002c1672dc920000000000000012658d00000000002c166485d10000000000000012658e00000000002c165929510000000000000012658f00000000002c1659a4cb0000000000000012658a00000000002c163d24500000000000000012658400000000002c16657f240000000000000012658000000000002c165fd5420000000000000012659000000000002c166244050000000000000012657d00000000002c167dd91b0000000000000012659700000000002c163e2af10000000000000012658500000000002c165f87090000000000000012658600000000002c16614caf0000000000000012658b00000000002c16434e290000000000000012659000000000002c164c82140000000000000012658200000000002c1645916a0000000000000012658b00000000002c1659d5e70000000000000012658900000000002c166dc1570000000000000012658d00000000002c1662f4050000000000000012658b00000000002c16642b0a0000000000000012659600000000002c1645c95a0000000000000012658500000000002c1684af9e0000000000000012659c00000000002c16557ab30000000000000012659400000000002c1662232b0000000000000012658d00000000002c164eaecc0000000000000012658600000000002c168b33be0000000000000012659800000000002c162e789f0000000000000012657d00000000002c164fc7eb0000000000000012658300000000002c16596f4d0000000000000012659300000000002c167bc4120000000000000012659700000000002c165ba3730000000000000012658d00000000002c166daa8a00000000000000126592
  | 10 => 0x2686fdb146000000000000002058d700000000002687174299000000000000002058e100000000002687005101000000000000002058d000000000002686e1d346000000000000002058cd0000000000268708be6e000000000000002058e50000000000268702d7bd000000000000002058d80000000000268700351b000000000000002058db000000000026870610ff000000000000002058d6000000000026870a3e4b000000000000002058d700000000002686e072d2000000000000002058c3000000000026870339d5000000000000002058d900000000002686fc95ce000000000000002058d700000000002686fcaa19000000000000002058d3000000000026871016c9000000000000002058e600000000002686f5a579000000000000002058ce00000000002686fa42ab000000000000002058d2000000000026870609b4000000000000002058d6000000000026871edfa7000000000000002058d9000000000026870464f4000000000000002058de0000000000268704dfd9000000000000002058d900000000002686fa4a53000000000000002058d000000000002686e957a3000000000000002058d600000000002686f9c3e7000000000000002058d4000000000026870528d8000000000000002058e200000000002686fc05b0000000000000002058d400000000002686f9d820000000000000002058d2000000000026870e5714000000000000002058dd00000000002686f297af000000000000002058ce00000000002686f13845000000000000002058d600000000002686fa6a9c000000000000002058ce00000000002686ebc997000000000000002058cd00000000002686f2360d000000000000002058d100000000002686f60a48000000000000002058d600000000002686f34f91000000000000002058cb00000000002686f63567000000000000002058db00000000002686f6159e000000000000002058d5000000000026871cc914000000000000002058e400000000002686f1abf6000000000000002058c900000000002686f6eaff000000000000002058d200000000002686f5b583000000000000002058ca
  | _ => 0
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P41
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
theorem branchEq : load1 = branches (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 40 249856 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 40 249856 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 40 249856 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 40 249856 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 40 249856 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 40 249856 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 40 249856 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 40 249856 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 40 249856 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 40 249856 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 40 249856 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) (i : Nat) (hi : 11 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 i 20 = 0 := by
  have : i = (i-11)+11 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 11 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 40 249856 (root0.val-1)) (key1.decode 40 249856 (root1.val-1)) (key2.decode 40 249856 (root2.val-1)) (key3.decode 40 249856 (root3.val-1)) (key4.decode 40 249856 (root4.val-1)) (key5.decode 40 249856 (root5.val-1)) (key6.decode 40 249856 (root6.val-1)) (key7.decode 40 249856 (root7.val-1)) (key8.decode 40 249856 (root8.val-1)) (key9.decode 40 249856 (root9.val-1)) (key10.decode 40 249856 (root10.val-1)) i hi)
end Astra.P41
end
