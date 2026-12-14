import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows17
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P47
def plan47 : Spec := ⟨47,22,717073,6,0x13202c252d091e0614041d22230727241a182110162a2e1c0f030a022611291b2b120d0c28080b15170e1f190501,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (20, 8), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8)]⟩

end Astra.P47
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan47 0 8 := .node 0 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 0) stored0 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored8 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 8))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node8 : Batch plan47 8 16 := .node 8 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 8) stored8 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan47 16 24 := .node 16 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 16) stored16 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored24 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 24))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node24 : Batch plan47 24 32 := .node 24 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 24) stored24 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan47 32 40 := .node 32 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 32) stored32 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored40 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 40))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node40 : Batch plan47 40 48 := .node 40 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 40) stored40 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan47 48 52 := .node 48 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 48) stored48 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored52 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 52))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node52 : Batch plan47 52 53 := .node 52 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 52) stored52 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan47 0 53 :=
  (Batch.join (Batch.join (Batch.join node0 node8) (Batch.join node16 node24)) (Batch.join (Batch.join node32 node40) (Batch.join node48 node52)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored53 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 53))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node53 : Batch plan47 53 61 := .node 53 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 53) stored53 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored61 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 61))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node61 : Batch plan47 61 69 := .node 61 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 61) stored61 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored69 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 69))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node69 : Batch plan47 69 77 := .node 69 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 69) stored69 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored77 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 77))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node77 : Batch plan47 77 85 := .node 77 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 77) stored77 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored85 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 85))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node85 : Batch plan47 85 93 := .node 85 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 85) stored85 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored93 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 93))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node93 : Batch plan47 93 101 := .node 93 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 93) stored93 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored101 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 101))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node101 : Batch plan47 101 105 := .node 101 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 101) stored101 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored105 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 105))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node105 : Batch plan47 105 106 := .node 105 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 105) stored105 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan47 53 106 :=
  (Batch.join (Batch.join (Batch.join node53 node61) (Batch.join node69 node77)) (Batch.join (Batch.join node85 node93) (Batch.join node101 node105)))
end Astra.P47
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored106 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 106))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node106 : Batch plan47 106 114 := .node 106 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 106) stored106 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored114 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 114))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node114 : Batch plan47 114 122 := .node 114 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 114) stored114 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored122 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 122))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node122 : Batch plan47 122 130 := .node 122 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 122) stored122 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored130 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 130))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node130 : Batch plan47 130 138 := .node 130 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 130) stored130 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored138 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 138))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node138 : Batch plan47 138 146 := .node 138 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 138) stored138 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored146 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 146))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node146 : Batch plan47 146 154 := .node 146 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 146) stored146 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored154 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 154))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node154 : Batch plan47 154 158 := .node 154 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 154) stored154 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored158 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 158))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node158 : Batch plan47 158 159 := .node 158 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 158) stored158 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan47 106 159 :=
  (Batch.join (Batch.join (Batch.join node106 node114) (Batch.join node122 node130)) (Batch.join (Batch.join node138 node146) (Batch.join node154 node158)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored159 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 159))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node159 : Batch plan47 159 167 := .node 159 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 159) stored159 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored167 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 167))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node167 : Batch plan47 167 175 := .node 167 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 167) stored167 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored175 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 175))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node175 : Batch plan47 175 183 := .node 175 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 175) stored175 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored183 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 183))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node183 : Batch plan47 183 191 := .node 183 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 183) stored183 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored191 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 191))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node191 : Batch plan47 191 199 := .node 191 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 191) stored191 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored199 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 199))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node199 : Batch plan47 199 207 := .node 199 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 199) stored199 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored207 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 207))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node207 : Batch plan47 207 211 := .node 207 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 207) stored207 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored211 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 211))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node211 : Batch plan47 211 212 := .node 211 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 211) stored211 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan47 159 212 :=
  (Batch.join (Batch.join (Batch.join node159 node167) (Batch.join node175 node183)) (Batch.join (Batch.join node191 node199) (Batch.join node207 node211)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored212 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 212))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node212 : Batch plan47 212 220 := .node 212 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 212) stored212 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored220 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 220))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node220 : Batch plan47 220 228 := .node 220 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 220) stored220 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored228 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 228))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node228 : Batch plan47 228 236 := .node 228 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 228) stored228 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored236 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 236))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node236 : Batch plan47 236 244 := .node 236 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 236) stored236 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored244 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 244))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node244 : Batch plan47 244 252 := .node 244 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 244) stored244 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored252 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 252))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node252 : Batch plan47 252 260 := .node 252 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 252) stored252 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored260 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 260))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node260 : Batch plan47 260 264 := .node 260 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 260) stored260 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored264 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 264))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node264 : Batch plan47 264 265 := .node 264 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 264) stored264 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan47 212 265 :=
  (Batch.join (Batch.join (Batch.join node212 node220) (Batch.join node228 node236)) (Batch.join (Batch.join node244 node252) (Batch.join node260 node264)))
end Astra.P47
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored265 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 265))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node265 : Batch plan47 265 273 := .node 265 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 265) stored265 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored273 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 273))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node273 : Batch plan47 273 281 := .node 273 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 273) stored273 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored281 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 281))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node281 : Batch plan47 281 289 := .node 281 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 281) stored281 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored289 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 289))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node289 : Batch plan47 289 297 := .node 289 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 289) stored289 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored297 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 297))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node297 : Batch plan47 297 305 := .node 297 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 297) stored297 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored305 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 305))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node305 : Batch plan47 305 313 := .node 305 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 305) stored305 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored313 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 313))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node313 : Batch plan47 313 317 := .node 313 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 313) stored313 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored317 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 317))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node317 : Batch plan47 317 318 := .node 317 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 317) stored317 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan47 265 318 :=
  (Batch.join (Batch.join (Batch.join node265 node273) (Batch.join node281 node289)) (Batch.join (Batch.join node297 node305) (Batch.join node313 node317)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored318 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 318))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node318 : Batch plan47 318 326 := .node 318 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 318) stored318 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored326 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 326))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node326 : Batch plan47 326 334 := .node 326 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 326) stored326 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored334 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 334))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node334 : Batch plan47 334 342 := .node 334 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 334) stored334 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored342 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 342))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node342 : Batch plan47 342 350 := .node 342 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 342) stored342 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored350 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 350))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node350 : Batch plan47 350 358 := .node 350 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 350) stored350 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored358 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 358))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node358 : Batch plan47 358 366 := .node 358 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 358) stored358 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored366 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 366))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node366 : Batch plan47 366 370 := .node 366 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 366) stored366 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored370 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 370))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node370 : Batch plan47 370 371 := .node 370 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 370) stored370 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan47 318 371 :=
  (Batch.join (Batch.join (Batch.join node318 node326) (Batch.join node334 node342)) (Batch.join (Batch.join node350 node358) (Batch.join node366 node370)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored371 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 371))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node371 : Batch plan47 371 379 := .node 371 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 371) stored371 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored379 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 379))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node379 : Batch plan47 379 387 := .node 379 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 379) stored379 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored387 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 387))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node387 : Batch plan47 387 395 := .node 387 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 387) stored387 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored395 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 395))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node395 : Batch plan47 395 403 := .node 395 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 395) stored395 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored403 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 403))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node403 : Batch plan47 403 411 := .node 403 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 403) stored403 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored411 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 411))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node411 : Batch plan47 411 419 := .node 411 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 411) stored411 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored419 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 419))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node419 : Batch plan47 419 423 := .node 419 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 419) stored419 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored423 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 423))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node423 : Batch plan47 423 424 := .node 423 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 423) stored423 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan47 371 424 :=
  (Batch.join (Batch.join (Batch.join node371 node379) (Batch.join node387 node395)) (Batch.join (Batch.join node403 node411) (Batch.join node419 node423)))
end Astra.P47
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored424 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 424))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node424 : Batch plan47 424 432 := .node 424 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 424) stored424 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored432 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 432))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node432 : Batch plan47 432 440 := .node 432 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 432) stored432 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored440 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 440))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node440 : Batch plan47 440 448 := .node 440 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 440) stored440 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored448 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 448))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node448 : Batch plan47 448 456 := .node 448 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 448) stored448 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored456 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 456))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node456 : Batch plan47 456 464 := .node 456 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 456) stored456 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored464 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 464))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node464 : Batch plan47 464 472 := .node 464 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 464) stored464 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored472 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 472))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node472 : Batch plan47 472 476 := .node 472 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 472) stored472 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored476 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 476))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node476 : Batch plan47 476 477 := .node 476 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 476) stored476 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan47 424 477 :=
  (Batch.join (Batch.join (Batch.join node424 node432) (Batch.join node440 node448)) (Batch.join (Batch.join node456 node464) (Batch.join node472 node476)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored477 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 477))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node477 : Batch plan47 477 485 := .node 477 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 477) stored477 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored485 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 485))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node485 : Batch plan47 485 493 := .node 485 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 485) stored485 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored493 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 493))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node493 : Batch plan47 493 501 := .node 493 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 493) stored493 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored501 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 501))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node501 : Batch plan47 501 509 := .node 501 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 501) stored501 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored509 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 509))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node509 : Batch plan47 509 517 := .node 509 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 509) stored509 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored517 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 517))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node517 : Batch plan47 517 525 := .node 517 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 517) stored517 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored525 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 525))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node525 : Batch plan47 525 529 := .node 525 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 525) stored525 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored529 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 529))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node529 : Batch plan47 529 530 := .node 529 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 529) stored529 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan47 477 530 :=
  (Batch.join (Batch.join (Batch.join node477 node485) (Batch.join node493 node501)) (Batch.join (Batch.join node509 node517) (Batch.join node525 node529)))
end Astra.P47
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored530 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 530))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node530 : Batch plan47 530 538 := .node 530 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 530) stored530 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored538 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 538))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node538 : Batch plan47 538 546 := .node 538 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 538) stored538 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored546 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 546))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node546 : Batch plan47 546 554 := .node 546 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 546) stored546 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored554 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 554))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node554 : Batch plan47 554 562 := .node 554 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 554) stored554 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored562 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 562))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node562 : Batch plan47 562 570 := .node 562 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 562) stored562 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored570 := held (ensure (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 570))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node570 : Batch plan47 570 578 := .node 570 3 (liftChecked (Archive.down8 1507328 8) (Archive.up8 1507328 8) (actual plan47 3 570) stored570 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored578 := held (ensure (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 578))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node578 : Batch plan47 578 582 := .node 578 2 (liftChecked (Archive.down8 753664 8) (Archive.up8 753664 8) (actual plan47 2 578) stored578 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored582 := held (ensure (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 582))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node582 : Batch plan47 582 583 := .node 582 0 (liftChecked (Archive.down8 188416 8) (Archive.up8 188416 8) (actual plan47 0 582) stored582 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan47 530 583 :=
  (Batch.join (Batch.join (Batch.join node530 node538) (Batch.join node546 node554)) (Batch.join (Batch.join node562 node570) (Batch.join node578 node582)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored583 := held (ensure (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 583))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node583 : Batch plan47 583 591 := .node 583 3 (liftChecked (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 583) stored583 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored591 := held (ensure (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 591))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node591 : Batch plan47 591 599 := .node 591 3 (liftChecked (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 591) stored591 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored599 := held (ensure (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 599))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node599 : Batch plan47 599 607 := .node 599 3 (liftChecked (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 599) stored599 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored607 := held (ensure (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 607))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node607 : Batch plan47 607 615 := .node 607 3 (liftChecked (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 607) stored607 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored615 := held (ensure (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 615))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node615 : Batch plan47 615 623 := .node 615 3 (liftChecked (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 615) stored615 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored623 := held (ensure (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 623))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node623 : Batch plan47 623 631 := .node 623 3 (liftChecked (Archive.down8 1507328 4) (Archive.up8 1507328 4) (actual plan47 3 623) stored623 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored631 := held (ensure (Archive.down8 753664 4) (Archive.up8 753664 4) (actual plan47 2 631))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node631 : Batch plan47 631 635 := .node 631 2 (liftChecked (Archive.down8 753664 4) (Archive.up8 753664 4) (actual plan47 2 631) stored631 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored635 := held (ensure (Archive.down8 188416 4) (Archive.up8 188416 4) (actual plan47 0 635))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node635 : Batch plan47 635 636 := .node 635 0 (liftChecked (Archive.down8 188416 4) (Archive.up8 188416 4) (actual plan47 0 635) stored635 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate11 : Batch plan47 583 636 :=
  (Batch.join (Batch.join (Batch.join node583 node591) (Batch.join node599 node607)) (Batch.join (Batch.join node615 node623) (Batch.join node631 node635)))
end Astra.P47
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored636 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 636))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node636 : Batch plan47 636 644 := .node 636 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 636) stored636 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored644 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 644))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node644 : Batch plan47 644 652 := .node 644 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 644) stored644 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored652 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 652))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node652 : Batch plan47 652 660 := .node 652 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 652) stored652 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored660 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 660))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node660 : Batch plan47 660 668 := .node 660 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 660) stored660 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored668 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 668))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node668 : Batch plan47 668 676 := .node 668 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 668) stored668 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored676 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 676))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node676 : Batch plan47 676 684 := .node 676 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 676) stored676 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored684 := held (ensure (Archive.down8 753664 2) (Archive.up8 753664 2) (actual plan47 2 684))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node684 : Batch plan47 684 688 := .node 684 2 (liftChecked (Archive.down8 753664 2) (Archive.up8 753664 2) (actual plan47 2 684) stored684 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored688 := held (ensure (Archive.down8 188416 2) (Archive.up8 188416 2) (actual plan47 0 688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node688 : Batch plan47 688 689 := .node 688 0 (liftChecked (Archive.down8 188416 2) (Archive.up8 188416 2) (actual plan47 0 688) stored688 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate12 : Batch plan47 636 689 :=
  (Batch.join (Batch.join (Batch.join node636 node644) (Batch.join node652 node660)) (Batch.join (Batch.join node668 node676) (Batch.join node684 node688)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored689 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 689))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node689 : Batch plan47 689 697 := .node 689 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 689) stored689 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored697 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 697))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node697 : Batch plan47 697 705 := .node 697 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 697) stored697 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored705 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 705))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node705 : Batch plan47 705 713 := .node 705 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 705) stored705 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored713 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 713))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node713 : Batch plan47 713 721 := .node 713 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 713) stored713 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored721 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 721))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node721 : Batch plan47 721 729 := .node 721 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 721) stored721 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored729 := held (ensure (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 729))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node729 : Batch plan47 729 737 := .node 729 3 (liftChecked (Archive.down8 1507328 2) (Archive.up8 1507328 2) (actual plan47 3 729) stored729 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored737 := held (ensure (Archive.down8 753664 2) (Archive.up8 753664 2) (actual plan47 2 737))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node737 : Batch plan47 737 741 := .node 737 2 (liftChecked (Archive.down8 753664 2) (Archive.up8 753664 2) (actual plan47 2 737) stored737 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored741 := held (ensure (Archive.down8 188416 2) (Archive.up8 188416 2) (actual plan47 0 741))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node741 : Batch plan47 741 742 := .node 741 0 (liftChecked (Archive.down8 188416 2) (Archive.up8 188416 2) (actual plan47 0 741) stored741 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate13 : Batch plan47 689 742 :=
  (Batch.join (Batch.join (Batch.join node689 node697) (Batch.join node705 node713)) (Batch.join (Batch.join node721 node729) (Batch.join node737 node741)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node742 : Batch plan47 742 746 := .node 742 2 (held (actual plan47 2 742))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node746 : Batch plan47 746 750 := .node 746 2 (held (actual plan47 2 746))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node750 : Batch plan47 750 754 := .node 750 2 (held (actual plan47 2 750))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node754 : Batch plan47 754 758 := .node 754 2 (held (actual plan47 2 754))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node758 : Batch plan47 758 762 := .node 758 2 (held (actual plan47 2 758))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node762 : Batch plan47 762 766 := .node 762 2 (held (actual plan47 2 762))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node766 : Batch plan47 766 770 := .node 766 2 (held (actual plan47 2 766))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node770 : Batch plan47 770 772 := .node 770 1 (held (actual plan47 1 770))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node772 : Batch plan47 772 774 := .node 772 1 (held (actual plan47 1 772))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node774 : Batch plan47 774 776 := .node 774 1 (held (actual plan47 1 774))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node776 : Batch plan47 776 778 := .node 776 1 (held (actual plan47 1 776))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node778 : Batch plan47 778 780 := .node 778 1 (held (actual plan47 1 778))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node780 : Batch plan47 780 782 := .node 780 1 (held (actual plan47 1 780))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node782 : Batch plan47 782 784 := .node 782 1 (held (actual plan47 1 782))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node784 : Batch plan47 784 786 := .node 784 1 (held (actual plan47 1 784))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node786 : Batch plan47 786 788 := .node 786 1 (held (actual plan47 1 786))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node788 : Batch plan47 788 790 := .node 788 1 (held (actual plan47 1 788))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node790 : Batch plan47 790 794 := .node 790 2 (held (actual plan47 2 790))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node794 : Batch plan47 794 795 := .node 794 0 (held (actual plan47 0 794))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate14 : Batch plan47 742 795 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node742 node746) (Batch.join node750 node754)) (Batch.join (Batch.join node758 node762) (Batch.join node766 (Batch.join node770 node772)))) (Batch.join (Batch.join (Batch.join node774 node776) (Batch.join node778 (Batch.join node780 node782))) (Batch.join (Batch.join node784 node786) (Batch.join node788 (Batch.join node790 node794)))))
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P47
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 53 0 plate0
  | 1 => panel 53 1 plate1
  | 2 => panel 53 2 plate2
  | 3 => panel 53 3 plate3
  | 4 => panel 53 4 plate4
  | 5 => panel 53 5 plate5
  | 6 => panel 53 6 plate6
  | 7 => panel 53 7 plate7
  | 8 => panel 53 8 plate8
  | 9 => panel 53 9 plate9
  | 10 => panel 53 10 plate10
  | 11 => panel 53 11 plate11
  | 12 => panel 53 12 plate12
  | 13 => panel 53 13 plate13
  | 14 => panel 53 14 plate14
  | _ => fun _ => 0
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P47
def fee1 : Nat → Nat
  | 0 => 18
  | 1 => 49
  | 2 => 133
  | 3 => 369
  | 4 => 1214
  | 5 => 3860
  | 6 => 12076
  | 7 => 37527
  | 8 => 117120
  | 9 => 365784
  | 10 => 1142480
  | 11 => 3567495
  | 12 => 11139784
  | 13 => 34785083
  | 14 => 90833552
  | _ => 0
def key0 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 46 217088 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 46 217088 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 46 217088 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 46 217088 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 46 217088 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 46 217088 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 46 217088 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 46 217088 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 46 217088 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 46 217088 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨1,16,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 46 217088 (fee1 10) key10 (source 10 20))
def key11 : Codec := ⟨2,10,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root11 := held (precode 46 217088 (fee1 11) key11 (source 11 20))
def key12 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root12 := held (precode 46 217088 (fee1 12) key12 (source 12 20))
def key13 : Codec := ⟨4,5,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root13 := held (precode 46 217088 (fee1 13) key13 (source 13 20))
def key14 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root14 := held (precode 46 217088 (fee1 14) key14 (source 14 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 46 217088 (root0.val-1)
  | 1,_ => key1.decode 46 217088 (root1.val-1)
  | 2,_ => key2.decode 46 217088 (root2.val-1)
  | 3,_ => key3.decode 46 217088 (root3.val-1)
  | 4,_ => key4.decode 46 217088 (root4.val-1)
  | 5,_ => key5.decode 46 217088 (root5.val-1)
  | 6,_ => key6.decode 46 217088 (root6.val-1)
  | 7,_ => key7.decode 46 217088 (root7.val-1)
  | 8,_ => key8.decode 46 217088 (root8.val-1)
  | 9,_ => key9.decode 46 217088 (root9.val-1)
  | 10,_ => key10.decode 46 217088 (root10.val-1)
  | 11,_ => key11.decode 46 217088 (root11.val-1)
  | 12,_ => key12.decode 46 217088 (root12.val-1)
  | 13,_ => key13.decode 46 217088 (root13.val-1)
  | 14,_ => key14.decode 46 217088 (root14.val-1)
  | _,_ => 0
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P47
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P47
def initialValues : Nat → Nat
  | 0 => 0x2cf8c000000000000000000010000000000000001c4fb00000000000000000001000000000000000000000000000000000000000000000000000000033da000000000000000000001000000000000000000000000000000000000000000000000000000028a8a00000000000000000001000000000000000000000000000000000000000000000000000000009bb70000000000000000000100000000000000014a4800000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027bf00000000000000000000100000000000000000000000000000000000000000000000000000001e9c30000000000000000000100000000000000018a2700000000000000000001000000000000000175770000000000000000000100000000000000032688000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021dbe00000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4b50000000000000000000100000000000000025dd800000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000002a6ea000000000000000000010000000000000000eb96000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010469000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xbcba000000000000000000010000000000000002f8e50000000000000000000100000000000000000000000000000000000000000000000000000001b43d0000000000000000000200000000000000011d7a000000000000000000010000000000000002dc67000000000000000000010000000000000001b39c000000000000000000010000000000000002c75d000000000000000000010000000000000001ad6700000000000000000001000000000000000271830000000000000000000100000000000000020577000000000000000000010000000000000003f98b0000000000000000000200000000000000030c98000000000000000000010000000000000001870a0000000000000000000100000000000000020afb000000000000000000010000000000000000a271000000000000000000010000000000000002cfda0000000000000000000100000000000000033d82000000000000000000010000000000000002465800000000000000000002000000000000000273de0000000000000000000200000000000000021b4a00000000000000000001000000000000000225f8000000000000000000010000000000000001f4ab00000000000000000001000000000000000000000000000000000000000000000000000000040b3800000000000000000002000000000000000057700000000000000000000100000000000000029fed000000000000000000010000000000000003c2f000000000000000000002000000000000000000000000000000000000000000000000000000018d9300000000000000000001000000000000000000000000000000000000000000000000000000035e7a000000000000000000020000000000000002c315000000000000000000010000000000000003182c0000000000000000000100000000000000000000000000000000000000000000000000000000de65000000000000000000010000000000000002fad00000000000000000000200000000000000036a1c0000000000000000000200000000000000032755000000000000000000010000000000000001509b0000000000000000000100000000000000000000000000000000000000000000000000000002764900000000000000000001000000000000000596ab0000000000000000000200000000000000010e330000000000000000000100000000000000022b4000000000000000000001
  | 2 => 0x164d20000000000000000000100000000000000071f140000000000000000000300000000000000054532000000000000000000030000000000000008dfa5000000000000000000040000000000000001e1650000000000000000000200000000000000054131000000000000000000030000000000000003fdd10000000000000000000300000000000000078cfe0000000000000000000400000000000000049dc9000000000000000000030000000000000004a991000000000000000000030000000000000004389d000000000000000000030000000000000007c97700000000000000000004000000000000000ab85d000000000000000000050000000000000008769500000000000000000004000000000000000090680000000000000000000100000000000000066d450000000000000000000300000000000000081c17000000000000000000040000000000000002b411000000000000000000020000000000000001fba3000000000000000000020000000000000002ee7f00000000000000000002000000000000000c3233000000000000000000050000000000000007413c0000000000000000000300000000000000052d13000000000000000000030000000000000009b73e0000000000000000000400000000000000073114000000000000000000030000000000000001530200000000000000000001000000000000000a8d500000000000000000000500000000000000011add0000000000000000000100000000000000085695000000000000000000040000000000000006f92e0000000000000000000400000000000000022e060000000000000000000100000000000000084eab00000000000000000003000000000000000809be0000000000000000000400000000000000054ca80000000000000000000200000000000000056766000000000000000000030000000000000007bbdc00000000000000000003000000000000000321fa000000000000000000030000000000000004741100000000000000000003000000000000000214670000000000000000000100000000000000023d2b000000000000000000020000000000000003eaa5000000000000000000020000000000000007113000000000000000000003000000000000000496fe0000000000000000000200000000000000045cbe0000000000000000000200000000000000053f35000000000000000000030000000000000009a9b600000000000000000004
  | 3 => 0xe0e5e000000000000000000080000000000000011f49b00000000000000000009000000000000000b832a000000000000000000060000000000000011fac500000000000000000009000000000000000f4cf1000000000000000000090000000000000010c99400000000000000000007000000000000001011ad000000000000000000080000000000000014b4c4000000000000000000090000000000000010514000000000000000000008000000000000000ce72b00000000000000000007000000000000000cbb0200000000000000000008000000000000000ce02500000000000000000006000000000000000bae1f00000000000000000004000000000000001421c200000000000000000009000000000000000ce83500000000000000000007000000000000000e67bf000000000000000000080000000000000012c0ba000000000000000000080000000000000011e8cb0000000000000000000900000000000000127391000000000000000000080000000000000010ff2200000000000000000008000000000000000c1e3900000000000000000006000000000000000b6a0d000000000000000000060000000000000011eafe0000000000000000000a00000000000000113cbe000000000000000000090000000000000011caf800000000000000000009000000000000001023e100000000000000000009000000000000000d2d6c00000000000000000006000000000000000b773400000000000000000007000000000000000eeb7c00000000000000000008000000000000000b95260000000000000000000700000000000000160e800000000000000000000b000000000000000d9c2e00000000000000000007000000000000000d34a900000000000000000007000000000000001326340000000000000000000900000000000000132a1f0000000000000000000a000000000000000f191400000000000000000007000000000000000f6e530000000000000000000700000000000000168f270000000000000000000b000000000000000f3a3e00000000000000000008000000000000000d337b0000000000000000000700000000000000129f540000000000000000000a00000000000000180a7b0000000000000000000c00000000000000102f640000000000000000000800000000000000105e1f00000000000000000008000000000000000f087c00000000000000000008000000000000000bb73d00000000000000000007
  | 4 => 0x36a81c0000000000000000001b0000000000000030df6d00000000000000000018000000000000002a5ae000000000000000000016000000000000002ffb1d000000000000000000180000000000000034839f0000000000000000001b000000000000002f03ad0000000000000000001700000000000000349d850000000000000000001b0000000000000033252b00000000000000000019000000000000003046a80000000000000000001a00000000000000304a63000000000000000000190000000000000036b03e0000000000000000001c000000000000003648eb0000000000000000001b000000000000003264440000000000000000001a000000000000002ce5dc000000000000000000180000000000000033954a0000000000000000001b00000000000000349f1f0000000000000000001b0000000000000034203c000000000000000000190000000000000038d8060000000000000000001b0000000000000032dd6b0000000000000000001a00000000000000353e990000000000000000001b0000000000000039f7850000000000000000001c000000000000003795c50000000000000000001b00000000000000330bae00000000000000000019000000000000002ff48500000000000000000018000000000000003449e80000000000000000001c0000000000000036e5800000000000000000001c0000000000000039dd1f0000000000000000001d0000000000000033db370000000000000000001b000000000000003611980000000000000000001d0000000000000036635a0000000000000000001b0000000000000034d9af0000000000000000001b00000000000000323ad20000000000000000001a000000000000003775e10000000000000000001b0000000000000039b7730000000000000000001d000000000000003507230000000000000000001a000000000000003476040000000000000000001b0000000000000037052c0000000000000000001b000000000000002f9c1000000000000000000019000000000000002bd719000000000000000000190000000000000038d6250000000000000000001d000000000000003262720000000000000000001b000000000000002eee0f0000000000000000001700000000000000394a070000000000000000001d00000000000000380d090000000000000000001b0000000000000035986a0000000000000000001b00000000000000338f3e0000000000000000001b
  | 5 => 0xa463370000000000000000005400000000000000b2003b0000000000000000005800000000000000aadb9e0000000000000000005700000000000000a800030000000000000000005600000000000000a614340000000000000000005300000000000000a97ee50000000000000000005600000000000000a10cbb0000000000000000005300000000000000a1505500000000000000000053000000000000009f737e0000000000000000005200000000000000a4559f0000000000000000005400000000000000a318900000000000000000005000000000000000a84b3b0000000000000000005700000000000000a397790000000000000000005400000000000000a7017a00000000000000000053000000000000009c8d220000000000000000005300000000000000ac20740000000000000000005600000000000000a2add00000000000000000005300000000000000a2387300000000000000000050000000000000009b95d70000000000000000005100000000000000a34b8c0000000000000000005400000000000000a964230000000000000000005600000000000000a0e44b0000000000000000005000000000000000a8caf700000000000000000054000000000000009c540a0000000000000000005100000000000000a0b2b30000000000000000005200000000000000a95d4300000000000000000056000000000000009f07110000000000000000005400000000000000a395200000000000000000005400000000000000aa8c860000000000000000005800000000000000a2d5a30000000000000000005100000000000000a612050000000000000000005500000000000000a686360000000000000000005700000000000000a74a9a0000000000000000005400000000000000a70a290000000000000000005200000000000000a0d77a0000000000000000005200000000000000ad4a960000000000000000005900000000000000a0d8b70000000000000000005100000000000000a373620000000000000000005400000000000000ac2d370000000000000000005800000000000000a2bcbc0000000000000000005200000000000000a021ec0000000000000000005100000000000000a6bb300000000000000000005700000000000000a0e5590000000000000000005100000000000000a22d210000000000000000005100000000000000a76c7b0000000000000000005600000000000000ada8f400000000000000000057
  | 6 => 0x203f51500000000000000000108000000000000020d3b2700000000000000000108000000000000020c70c00000000000000000010800000000000002014a6b000000000000000001060000000000000205b81d0000000000000000010a0000000000000201d6e30000000000000000010300000000000002048e2f0000000000000000010700000000000001fc22fb000000000000000001050000000000000203a15b000000000000000001070000000000000200f93b0000000000000000010900000000000002047fe7000000000000000001080000000000000207eaa500000000000000000106000000000000020ca24c0000000000000000010b000000000000020870680000000000000000010b00000000000002056b7e000000000000000001070000000000000200fc99000000000000000001060000000000000208d12f0000000000000000010c000000000000020a358d0000000000000000010700000000000002025fe80000000000000000010800000000000001fbc98b0000000000000000010400000000000002030de600000000000000000106000000000000020307800000000000000000010800000000000001f2b80a0000000000000000010300000000000002098bf90000000000000000010b00000000000001ffe5a90000000000000000010500000000000001fe89e90000000000000000010300000000000002029b1a0000000000000000010400000000000001feab080000000000000000010500000000000001fccef8000000000000000001040000000000000209db86000000000000000001070000000000000207cbc60000000000000000010500000000000002069e8600000000000000000107000000000000020cd184000000000000000001090000000000000202675d0000000000000000010500000000000001f6c1690000000000000000010200000000000001f7328b00000000000000000101000000000000020e96f20000000000000000010b00000000000002048e3d0000000000000000010900000000000002004ea90000000000000000010100000000000001fb07670000000000000000010500000000000001fa7fb20000000000000000010500000000000001f6fda300000000000000000103000000000000020dde170000000000000000010b000000000000020b93ad000000000000000001090000000000000208c7b100000000000000000107000000000000020083ff00000000000000000103
  | 7 => 0x63d26e40000000000000000032f000000000000063fdf7e0000000000000000032d000000000000064dd9550000000000000000033300000000000006420cf100000000000000000331000000000000063536d30000000000000000032b0000000000000658d89d0000000000000000033800000000000006495943000000000000000003360000000000000632d1540000000000000000032e000000000000063ffe300000000000000000032f000000000000063127980000000000000000032b0000000000000649dbd700000000000000000330000000000000065083c6000000000000000003350000000000000635aed4000000000000000003270000000000000642caa40000000000000000032f000000000000064095540000000000000000032f000000000000063ce0390000000000000000032b000000000000064b21ba00000000000000000335000000000000064fb89a00000000000000000332000000000000063f984b0000000000000000033200000000000006486ec80000000000000000033000000000000006509c67000000000000000003340000000000000643d3440000000000000000032f000000000000063b3ffa00000000000000000332000000000000064357790000000000000000032d0000000000000641157a00000000000000000333000000000000064b095400000000000000000332000000000000063552a70000000000000000032a000000000000063f00bb0000000000000000032f0000000000000638f3570000000000000000032d0000000000000638307d0000000000000000032c00000000000006435ed00000000000000000032e000000000000063b4d500000000000000000032f0000000000000643a30b0000000000000000032d000000000000063f7a22000000000000000003330000000000000647f5ba00000000000000000331000000000000063e3b5b00000000000000000332000000000000063da1940000000000000000032c000000000000063eb5f80000000000000000032e0000000000000647cfb700000000000000000333000000000000063be6f10000000000000000032f000000000000063b34cf000000000000000003320000000000000645716900000000000000000331000000000000064447940000000000000000032e0000000000000641539f000000000000000003330000000000000649e0e50000000000000000032f0000000000000641b90c00000000000000000330
  | 8 => 0x138ede4b000000000000000009f300000000000013983562000000000000000009f8000000000000137a707d000000000000000009e9000000000000138a9385000000000000000009f5000000000000137ff1a8000000000000000009f200000000000013806239000000000000000009eb00000000000013985a84000000000000000009f600000000000013758b2f000000000000000009f50000000000001372e0d7000000000000000009ed00000000000013877cb1000000000000000009f6000000000000137d6eb2000000000000000009ed0000000000001389ad60000000000000000009ed0000000000001386e611000000000000000009f5000000000000138bafb8000000000000000009f30000000000001389850d000000000000000009f5000000000000139c8f79000000000000000009f6000000000000138327ac000000000000000009ec000000000000137d2d23000000000000000009eb00000000000013891adb000000000000000009f4000000000000139495d9000000000000000009f6000000000000138b909b000000000000000009ee000000000000139a1049000000000000000009f7000000000000138cf8c0000000000000000009f50000000000001380bede000000000000000009ed0000000000001384c246000000000000000009f1000000000000138cb174000000000000000009f10000000000001384e04e000000000000000009f3000000000000138fc0ed000000000000000009f50000000000001388794e000000000000000009f400000000000013875901000000000000000009f4000000000000138a6e8c000000000000000009ee0000000000001381dc7a000000000000000009f10000000000001387b4af000000000000000009f2000000000000139165f0000000000000000009f80000000000001386a9b6000000000000000009f0000000000000138b90b3000000000000000009f400000000000013872b23000000000000000009f20000000000001388aac6000000000000000009f2000000000000137eb809000000000000000009ef000000000000137f9b6a000000000000000009ef000000000000138d95a5000000000000000009fa0000000000001394f9a1000000000000000009f7000000000000137fc5c8000000000000000009eb0000000000001389af12000000000000000009f200000000000013882ca5000000000000000009f50000000000001389ace8000000000000000009f3
  | 9 => 0x3cf4d2f700000000000000001f0a0000000000003cfb639800000000000000001f080000000000003d0a635300000000000000001f170000000000003d1a44e000000000000000001f190000000000003d03e31300000000000000001f110000000000003d0b2ff100000000000000001f120000000000003d041a4f00000000000000001f0a0000000000003cfc68ec00000000000000001f110000000000003cf997e600000000000000001f150000000000003d00f5db00000000000000001f120000000000003d005c1a00000000000000001f110000000000003cf25baf00000000000000001f090000000000003d0315c800000000000000001f120000000000003cf623b500000000000000001f080000000000003d0e991600000000000000001f170000000000003d0cbed600000000000000001f100000000000003d019e7d00000000000000001f130000000000003d15488100000000000000001f130000000000003d04ab2100000000000000001f130000000000003d14317c00000000000000001f110000000000003cfb98c400000000000000001f090000000000003d11fd5800000000000000001f120000000000003cfd759600000000000000001f0f0000000000003d06a45d00000000000000001f150000000000003d10c73100000000000000001f130000000000003cff338400000000000000001f100000000000003d06389e00000000000000001f120000000000003cf3be3600000000000000001f0d0000000000003cf51d4200000000000000001f0d0000000000003cee747d00000000000000001f0d0000000000003d0a9da800000000000000001f130000000000003d01e36e00000000000000001f100000000000003d016dda00000000000000001f0a0000000000003cfea17000000000000000001f0f0000000000003cfdc52700000000000000001f120000000000003d04ca4700000000000000001f110000000000003cfb0e4600000000000000001f0d0000000000003d0765e500000000000000001f140000000000003cfccf4000000000000000001f110000000000003cf0cd5a00000000000000001f0a0000000000003cf5871b00000000000000001f0e0000000000003cfad17000000000000000001f0a0000000000003d13faa100000000000000001f170000000000003cf236b100000000000000001f080000000000003d02a67200000000000000001f0d0000000000003d09317200000000000000001f12
  | 10 => 0xbe8dcc1900000000000000006106000000000000be91f1c500000000000000006104000000000000be89e04200000000000000006101000000000000be8e0389000000000000000060fc000000000000be89aaec00000000000000006105000000000000be7ff32200000000000000006101000000000000be82c9b400000000000000006100000000000000be87a07200000000000000006105000000000000be7df52500000000000000006101000000000000be822c1700000000000000006102000000000000be8831b600000000000000006108000000000000be9afa0c0000000000000000610f000000000000beac05bd00000000000000006110000000000000be9b74360000000000000000610a000000000000be7d3447000000000000000060fd000000000000be808c48000000000000000060ff000000000000be8aa7d900000000000000006107000000000000be947d5500000000000000006100000000000000be90101200000000000000006106000000000000be96f20300000000000000006107000000000000bea34daf0000000000000000610f000000000000be78de79000000000000000060fb000000000000be7b9e0a000000000000000060ff000000000000be9ceeeb0000000000000000610f000000000000be72be4c000000000000000060fc000000000000bea1b1400000000000000000610e000000000000be901ab700000000000000006107000000000000be702fc2000000000000000060ff000000000000be908e7100000000000000006106000000000000be92faa80000000000000000610e000000000000be7cd33b00000000000000006101000000000000be954ce60000000000000000610a000000000000be95401d00000000000000006107000000000000be9460ed00000000000000006103000000000000be788aee00000000000000006100000000000000be829b66000000000000000060ff000000000000be8d288700000000000000006108000000000000be7eea34000000000000000060fd000000000000be89cd9700000000000000006107000000000000be62d31900000000000000006100000000000000be9dcf4900000000000000006107000000000000be88247500000000000000006106000000000000be87245d00000000000000006100000000000000be8cee330000000000000000610b000000000000be830e98000000000000000060fd000000000000be94440f00000000000000006109
  | 11 => 0x252f6767b00000000000000012ef50000000000025307857a00000000000000012ef30000000000025306f10d00000000000000012ef200000000000252f6368f00000000000000012eee00000000000252f9ccdc00000000000000012ef2000000000002531d77ee00000000000000012efb00000000000252f1737700000000000000012ef30000000000025304ac9f00000000000000012ef80000000000025317095600000000000000012eff00000000000252f440ec00000000000000012eee00000000000252e11bec00000000000000012eed00000000000252eede2500000000000000012eeb000000000002530c698800000000000000012ef300000000000252dcf22100000000000000012ee900000000000252eb16d500000000000000012eef0000000000025305ea6e00000000000000012ef800000000000252f756e200000000000000012ef30000000000025305e80200000000000000012ef300000000000252f7897000000000000000012eed0000000000025307593900000000000000012ef500000000000252ec591500000000000000012ee700000000000252ff758400000000000000012efb00000000000252e8937000000000000000012eee00000000000252f984ce00000000000000012eed00000000000252faa7e900000000000000012ef9000000000002530aecb000000000000000012ef000000000000252d5495200000000000000012ee800000000000253280fd200000000000000012f0c0000000000025309eac200000000000000012ef300000000000252f07f3f00000000000000012eea00000000000252df29d000000000000000012eec00000000000252f5ad1400000000000000012ef300000000000252f8459500000000000000012ef4000000000002530c484100000000000000012ef20000000000025309d94700000000000000012efe00000000000252dedff700000000000000012eec0000000000025309269100000000000000012ef300000000000252ed2e9400000000000000012ef100000000000252dba9ca00000000000000012ee700000000000252e9535200000000000000012ef7000000000002530cd89400000000000000012ef70000000000025300ac5800000000000000012ef200000000000252e9297100000000000000012eeb00000000000252fd251d00000000000000012ef600000000000252fa22a200000000000000012ef10000000000025306bb8300000000000000012ef4
  | 12 => 0x741ced05e0000000000000003b1f600000000000741df68e80000000000000003b1fc00000000000741d60a950000000000000003b1f800000000000741e4b5140000000000000003b1fb00000000000741f8282f0000000000000003b20300000000000741ed7f1f0000000000000003b1f700000000000741d33e8d0000000000000003b1fa00000000000741ad4bfb0000000000000003b1e500000000000741c33f310000000000000003b1ee00000000000741c9fb9a0000000000000003b1f600000000000741e9f9f70000000000000003b20300000000000741c92c970000000000000003b1f100000000000741d1a6d90000000000000003b1f000000000000741ef27bd0000000000000003b20300000000000741beb9220000000000000003b1f700000000000741c7fa050000000000000003b1f300000000000741c4b8120000000000000003b1f300000000000742123d250000000000000003b20900000000000741f364f70000000000000003b1ff00000000000741e22fd60000000000000003b1f200000000000741cc11130000000000000003b1f600000000000741d4cee10000000000000003b1fb00000000000741e4cdde0000000000000003b20000000000000741f1f6e40000000000000003b1fe00000000000741d5a6240000000000000003b1f900000000000741cd8d330000000000000003b1ec00000000000741dd203d0000000000000003b1ff00000000000741e071c20000000000000003b1ef00000000000741db3ce60000000000000003b1fa00000000000741ea0ccb0000000000000003b1ff00000000000741e7adf60000000000000003b20300000000000741e2fd670000000000000003b1f900000000000741dec17a0000000000000003b1f900000000000741ea24da0000000000000003b1fb00000000000741e7f4800000000000000003b1f700000000000741c73a880000000000000003b1fa00000000000741e6c8e80000000000000003b1fd00000000000741dcd9ac0000000000000003b1fb00000000000741d3fdde0000000000000003b1fc00000000000741f449740000000000000003b2090000000000074206b2260000000000000003b1fe00000000000741c619d70000000000000003b1f200000000000741d2bb810000000000000003b1ff00000000000741e595d80000000000000003b1fe00000000000741c85d420000000000000003b1ef00000000000741e092d80000000000000003b1f3
  | 13 => 0x16a96819af000000000000000b89e7000000000016a94cbd35000000000000000b89dd000000000016a977207b000000000000000b89f3000000000016a9775ac4000000000000000b89e9000000000016a9795322000000000000000b89e7000000000016a932320e000000000000000b89d2000000000016a961e262000000000000000b89e8000000000016a96b89d4000000000000000b89f4000000000016a9578128000000000000000b89e8000000000016a92dbf7b000000000000000b89dc000000000016a968b822000000000000000b89e4000000000016a95c58c6000000000000000b89ea000000000016a980c35e000000000000000b89f1000000000016a94527e9000000000000000b89d8000000000016a95979bc000000000000000b89e9000000000016a9664613000000000000000b89ea000000000016a96078e5000000000000000b89e8000000000016a9581477000000000000000b89d9000000000016a984fdee000000000000000b89e9000000000016a94b52ea000000000000000b89dc000000000016a96600e8000000000000000b89ea000000000016a9541295000000000000000b89e2000000000016a98fc3fd000000000000000b89f0000000000016a94aa796000000000000000b89d9000000000016a973445b000000000000000b89ea000000000016a974103f000000000000000b89f1000000000016a96a7c33000000000000000b89e9000000000016a97e3186000000000000000b89e7000000000016a954d648000000000000000b89e5000000000016a957c176000000000000000b89e1000000000016a956b117000000000000000b89e1000000000016a95682f8000000000000000b89e1000000000016a98faa85000000000000000b89f4000000000016a96326db000000000000000b89e3000000000016a970a9a6000000000000000b89e8000000000016a94eb966000000000000000b89e7000000000016a95e680e000000000000000b89e3000000000016a9482de3000000000000000b89e5000000000016a957d50c000000000000000b89e5000000000016a97399a8000000000000000b89e6000000000016a96417f0000000000000000b89da000000000016a944d65c000000000000000b89e4000000000016a9603544000000000000000b89e7000000000016a9342e15000000000000000b89d7000000000016a96091f0000000000000000b89f5000000000016a94e9b83000000000000000b89e0
  | 14 => 0x3436630cd7000000000000001e217900000000003436488618000000000000001e2172000000000034364bd5a2000000000000001e216b000000000034366ac129000000000000001e2175000000000034367c60cf000000000000001e21790000000000343644b084000000000000001e217800000000003436426beb000000000000001e217600000000003436412d8c000000000000001e216900000000003436545a5b000000000000001e217100000000003436239445000000000000001e2174000000000034365f83ae000000000000001e217200000000003436549c28000000000000001e2172000000000034364747eb000000000000001e2169000000000034363de846000000000000001e217500000000003436656d76000000000000001e2179000000000034366ae0d4000000000000001e217c000000000034364910c2000000000000001e21690000000000343629b12b000000000000001e2162000000000034367744f7000000000000001e2176000000000034364eb5a4000000000000001e217b000000000034363f43ae000000000000001e216a000000000034363c8d55000000000000001e216e0000000000343659804e000000000000001e2166000000000034366ad094000000000000001e217e000000000034366eaa6a000000000000001e217a0000000000343648ef23000000000000001e216c0000000000343674c3ad000000000000001e217d0000000000343626a756000000000000001e2158000000000034364b8e61000000000000001e2173000000000034365866db000000000000001e21760000000000343652305e000000000000001e2175000000000034363cdc34000000000000001e216f000000000034367eaa2b000000000000001e2175000000000034364541bc000000000000001e217400000000003436265826000000000000001e2161000000000034364fe070000000000000001e217500000000003436410664000000000000001e216d00000000003436617efe000000000000001e2181000000000034364db460000000000000001e217500000000003436876222000000000000001e218400000000003436310728000000000000001e2167000000000034364d6357000000000000001e217b0000000000343670a5e9000000000000001e217a00000000003436374e05000000000000001e217100000000003436419148000000000000001e216e00000000003436475c50000000000000001e2178
  | _ => 0
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P47
def branches (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : Nat → Nat → Nat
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
  | 14,_ => a14
  | _,_ => 0
theorem branchEq : load1 = branches (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 46 217088 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 46 217088 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 46 217088 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 46 217088 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 46 217088 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 46 217088 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 46 217088 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 46 217088 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 46 217088 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 46 217088 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 46 217088 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 11 20 = a11 := rfl
theorem saved11 : load1 11 20 = key11.decode 46 217088 (root11.val-1) :=
  (congrFun (congrFun branchEq 11) 20).trans (branch11 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 12 20 = a12 := rfl
theorem saved12 : load1 12 20 = key12.decode 46 217088 (root12.val-1) :=
  (congrFun (congrFun branchEq 12) 20).trans (branch12 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 13 20 = a13 := rfl
theorem saved13 : load1 13 20 = key13.decode 46 217088 (root13.val-1) :=
  (congrFun (congrFun branchEq 13) 20).trans (branch13 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branch14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 14 20 = a14 := rfl
theorem saved14 : load1 14 20 = key14.decode 46 217088 (root14.val-1) :=
  (congrFun (congrFun branchEq 14) 20).trans (branch14 (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) (i : Nat) (hi : 15 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 i 20 = 0 := by
  have : i = (i-15)+15 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 15 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 46 217088 (root0.val-1)) (key1.decode 46 217088 (root1.val-1)) (key2.decode 46 217088 (root2.val-1)) (key3.decode 46 217088 (root3.val-1)) (key4.decode 46 217088 (root4.val-1)) (key5.decode 46 217088 (root5.val-1)) (key6.decode 46 217088 (root6.val-1)) (key7.decode 46 217088 (root7.val-1)) (key8.decode 46 217088 (root8.val-1)) (key9.decode 46 217088 (root9.val-1)) (key10.decode 46 217088 (root10.val-1)) (key11.decode 46 217088 (root11.val-1)) (key12.decode 46 217088 (root12.val-1)) (key13.decode 46 217088 (root13.val-1)) (key14.decode 46 217088 (root14.val-1)) i hi)
end Astra.P47
end
