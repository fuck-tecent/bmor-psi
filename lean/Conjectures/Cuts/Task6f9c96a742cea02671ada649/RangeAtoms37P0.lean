import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows29
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P37
def plan37 : Spec := ⟨37,24,657317,6,0x131c0e07160b180c0603140a05151d2123241209171e0f1a0d191f22111b201008040201,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (20, 8), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8)]⟩

end Astra.P37
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan37 0 8 := .node 0 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 0) stored0 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored8 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 8))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node8 : Batch plan37 8 16 := .node 8 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 8) stored8 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored16 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 16))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node16 : Batch plan37 16 24 := .node 16 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 16) stored16 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored24 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 24))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node24 : Batch plan37 24 32 := .node 24 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 24) stored24 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan37 32 40 := .node 32 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 32) stored32 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored40 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 40))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node40 : Batch plan37 40 48 := .node 40 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 40) stored40 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored48 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 48))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node48 : Batch plan37 48 56 := .node 48 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 48) stored48 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored56 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 56))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node56 : Batch plan37 56 64 := .node 56 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 56) stored56 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan37 64 68 := .node 64 2 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 64) stored64 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan37 0 68 :=
  (Batch.join (Batch.join (Batch.join node0 node8) (Batch.join node16 node24)) (Batch.join (Batch.join node32 node40) (Batch.join node48 (Batch.join node56 node64))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored68 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 68))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node68 : Batch plan37 68 76 := .node 68 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 68) stored68 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored76 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 76))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node76 : Batch plan37 76 84 := .node 76 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 76) stored76 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored84 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 84))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node84 : Batch plan37 84 92 := .node 84 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 84) stored84 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored92 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 92))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node92 : Batch plan37 92 100 := .node 92 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 92) stored92 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored100 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 100))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node100 : Batch plan37 100 108 := .node 100 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 100) stored100 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored108 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 108))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node108 : Batch plan37 108 116 := .node 108 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 108) stored108 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored116 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 116))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node116 : Batch plan37 116 124 := .node 116 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 116) stored116 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored124 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 124))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node124 : Batch plan37 124 132 := .node 124 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 124) stored124 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored132 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 132))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node132 : Batch plan37 132 136 := .node 132 2 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 132) stored132 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan37 68 136 :=
  (Batch.join (Batch.join (Batch.join node68 node76) (Batch.join node84 node92)) (Batch.join (Batch.join node100 node108) (Batch.join node116 (Batch.join node124 node132))))
end Astra.P37
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored136 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 136))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node136 : Batch plan37 136 144 := .node 136 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 136) stored136 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored144 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 144))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node144 : Batch plan37 144 152 := .node 144 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 144) stored144 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored152 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 152))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node152 : Batch plan37 152 160 := .node 152 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 152) stored152 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored160 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node160 : Batch plan37 160 168 := .node 160 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 160) stored160 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored168 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 168))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node168 : Batch plan37 168 176 := .node 168 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 168) stored168 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored176 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 176))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node176 : Batch plan37 176 184 := .node 176 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 176) stored176 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored184 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 184))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node184 : Batch plan37 184 192 := .node 184 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 184) stored184 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan37 192 200 := .node 192 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 192) stored192 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored200 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 200))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node200 : Batch plan37 200 204 := .node 200 2 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 200) stored200 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan37 136 204 :=
  (Batch.join (Batch.join (Batch.join node136 node144) (Batch.join node152 node160)) (Batch.join (Batch.join node168 node176) (Batch.join node184 (Batch.join node192 node200))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored204 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 204))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node204 : Batch plan37 204 212 := .node 204 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 204) stored204 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored212 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 212))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node212 : Batch plan37 212 220 := .node 212 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 212) stored212 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored220 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 220))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node220 : Batch plan37 220 228 := .node 220 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 220) stored220 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored228 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 228))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node228 : Batch plan37 228 236 := .node 228 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 228) stored228 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored236 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 236))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node236 : Batch plan37 236 244 := .node 236 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 236) stored236 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored244 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 244))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node244 : Batch plan37 244 252 := .node 244 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 244) stored244 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored252 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 252))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node252 : Batch plan37 252 260 := .node 252 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 252) stored252 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored260 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 260))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node260 : Batch plan37 260 268 := .node 260 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 260) stored260 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored268 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 268))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node268 : Batch plan37 268 272 := .node 268 2 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 268) stored268 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan37 204 272 :=
  (Batch.join (Batch.join (Batch.join node204 node212) (Batch.join node220 node228)) (Batch.join (Batch.join node236 node244) (Batch.join node252 (Batch.join node260 node268))))
end Astra.P37
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored272 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 272))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node272 : Batch plan37 272 280 := .node 272 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 272) stored272 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored280 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 280))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node280 : Batch plan37 280 288 := .node 280 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 280) stored280 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored288 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 288))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node288 : Batch plan37 288 296 := .node 288 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 288) stored288 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored296 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 296))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node296 : Batch plan37 296 304 := .node 296 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 296) stored296 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored304 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 304))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node304 : Batch plan37 304 312 := .node 304 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 304) stored304 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored312 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 312))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node312 : Batch plan37 312 320 := .node 312 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 312) stored312 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored320 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 320))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node320 : Batch plan37 320 328 := .node 320 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 320) stored320 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored328 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 328))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node328 : Batch plan37 328 336 := .node 328 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 328) stored328 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored336 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 336))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node336 : Batch plan37 336 340 := .node 336 2 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 336) stored336 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan37 272 340 :=
  (Batch.join (Batch.join (Batch.join node272 node280) (Batch.join node288 node296)) (Batch.join (Batch.join node304 node312) (Batch.join node320 (Batch.join node328 node336))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored340 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 340))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node340 : Batch plan37 340 348 := .node 340 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 340) stored340 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored348 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 348))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node348 : Batch plan37 348 356 := .node 348 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 348) stored348 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored356 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 356))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node356 : Batch plan37 356 364 := .node 356 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 356) stored356 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored364 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 364))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node364 : Batch plan37 364 372 := .node 364 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 364) stored364 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored372 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 372))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node372 : Batch plan37 372 380 := .node 372 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 372) stored372 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored380 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 380))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node380 : Batch plan37 380 388 := .node 380 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 380) stored380 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored388 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 388))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node388 : Batch plan37 388 396 := .node 388 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 388) stored388 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored396 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 396))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node396 : Batch plan37 396 404 := .node 396 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 396) stored396 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored404 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 404))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node404 : Batch plan37 404 408 := .node 404 2 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 404) stored404 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan37 340 408 :=
  (Batch.join (Batch.join (Batch.join node340 node348) (Batch.join node356 node364)) (Batch.join (Batch.join node372 node380) (Batch.join node388 (Batch.join node396 node404))))
end Astra.P37
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored408 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 408))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node408 : Batch plan37 408 416 := .node 408 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 408) stored408 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored416 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 416))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node416 : Batch plan37 416 424 := .node 416 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 416) stored416 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored424 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 424))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node424 : Batch plan37 424 432 := .node 424 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 424) stored424 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored432 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 432))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node432 : Batch plan37 432 440 := .node 432 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 432) stored432 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored440 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 440))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node440 : Batch plan37 440 448 := .node 440 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 440) stored440 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored448 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 448))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node448 : Batch plan37 448 456 := .node 448 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 448) stored448 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored456 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 456))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node456 : Batch plan37 456 464 := .node 456 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 456) stored456 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored464 := held (ensure (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 464))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node464 : Batch plan37 464 472 := .node 464 3 (liftChecked (Archive.down8 1179648 8) (Archive.up8 1179648 8) (actual plan37 3 464) stored464 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored472 := held (ensure (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 472))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node472 : Batch plan37 472 476 := .node 472 2 (liftChecked (Archive.down8 589824 8) (Archive.up8 589824 8) (actual plan37 2 472) stored472 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate6 : Batch plan37 408 476 :=
  (Batch.join (Batch.join (Batch.join node408 node416) (Batch.join node424 node432)) (Batch.join (Batch.join node440 node448) (Batch.join node456 (Batch.join node464 node472))))
end Astra.P37
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored476 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 476))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node476 : Batch plan37 476 484 := .node 476 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 476) stored476 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored484 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 484))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node484 : Batch plan37 484 492 := .node 484 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 484) stored484 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored492 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 492))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node492 : Batch plan37 492 500 := .node 492 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 492) stored492 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored500 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 500))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node500 : Batch plan37 500 508 := .node 500 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 500) stored500 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored508 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 508))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node508 : Batch plan37 508 516 := .node 508 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 508) stored508 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored516 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 516))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node516 : Batch plan37 516 524 := .node 516 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 516) stored516 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored524 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 524))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node524 : Batch plan37 524 532 := .node 524 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 524) stored524 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored532 := held (ensure (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 532))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node532 : Batch plan37 532 540 := .node 532 3 (liftChecked (Archive.down8 1179648 4) (Archive.up8 1179648 4) (actual plan37 3 532) stored532 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored540 := held (ensure (Archive.down8 589824 4) (Archive.up8 589824 4) (actual plan37 2 540))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node540 : Batch plan37 540 544 := .node 540 2 (liftChecked (Archive.down8 589824 4) (Archive.up8 589824 4) (actual plan37 2 540) stored540 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate7 : Batch plan37 476 544 :=
  (Batch.join (Batch.join (Batch.join node476 node484) (Batch.join node492 node500)) (Batch.join (Batch.join node508 node516) (Batch.join node524 (Batch.join node532 node540))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored544 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 544))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node544 : Batch plan37 544 552 := .node 544 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 544) stored544 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored552 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 552))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node552 : Batch plan37 552 560 := .node 552 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 552) stored552 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored560 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 560))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node560 : Batch plan37 560 568 := .node 560 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 560) stored560 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored568 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 568))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node568 : Batch plan37 568 576 := .node 568 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 568) stored568 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored576 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 576))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node576 : Batch plan37 576 584 := .node 576 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 576) stored576 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored584 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 584))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node584 : Batch plan37 584 592 := .node 584 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 584) stored584 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored592 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 592))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node592 : Batch plan37 592 600 := .node 592 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 592) stored592 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored600 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 600))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node600 : Batch plan37 600 608 := .node 600 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 600) stored600 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored608 := held (ensure (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 608))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node608 : Batch plan37 608 612 := .node 608 2 (liftChecked (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 608) stored608 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate8 : Batch plan37 544 612 :=
  (Batch.join (Batch.join (Batch.join node544 node552) (Batch.join node560 node568)) (Batch.join (Batch.join node576 node584) (Batch.join node592 (Batch.join node600 node608))))
end Astra.P37
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P37
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored612 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 612))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node612 : Batch plan37 612 620 := .node 612 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 612) stored612 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored620 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 620))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node620 : Batch plan37 620 628 := .node 620 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 620) stored620 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored628 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 628))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node628 : Batch plan37 628 636 := .node 628 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 628) stored628 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored636 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 636))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node636 : Batch plan37 636 644 := .node 636 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 636) stored636 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored644 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 644))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node644 : Batch plan37 644 652 := .node 644 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 644) stored644 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored652 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 652))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node652 : Batch plan37 652 660 := .node 652 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 652) stored652 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored660 := held (ensure (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 660))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node660 : Batch plan37 660 668 := .node 660 3 (liftChecked (Archive.down8 1179648 2) (Archive.up8 1179648 2) (actual plan37 3 660) stored660 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored668 := held (ensure (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 668))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node668 : Batch plan37 668 672 := .node 668 2 (liftChecked (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 668) stored668 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored672 := held (ensure (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 672))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node672 : Batch plan37 672 676 := .node 672 2 (liftChecked (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 672) stored672 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored676 := held (ensure (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 676))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node676 : Batch plan37 676 680 := .node 676 2 (liftChecked (Archive.down8 589824 2) (Archive.up8 589824 2) (actual plan37 2 676) stored676 (by decide))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate9 : Batch plan37 612 680 :=
  (Batch.join (Batch.join (Batch.join node612 node620) (Batch.join node628 (Batch.join node636 node644))) (Batch.join (Batch.join node652 node660) (Batch.join node668 (Batch.join node672 node676))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node680 : Batch plan37 680 684 := .node 680 2 (held (actual plan37 2 680))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node684 : Batch plan37 684 688 := .node 684 2 (held (actual plan37 2 684))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node688 : Batch plan37 688 692 := .node 688 2 (held (actual plan37 2 688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node692 : Batch plan37 692 696 := .node 692 2 (held (actual plan37 2 692))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node696 : Batch plan37 696 700 := .node 696 2 (held (actual plan37 2 696))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node700 : Batch plan37 700 702 := .node 700 1 (held (actual plan37 1 700))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node702 : Batch plan37 702 704 := .node 702 1 (held (actual plan37 1 702))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node704 : Batch plan37 704 706 := .node 704 1 (held (actual plan37 1 704))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node706 : Batch plan37 706 708 := .node 706 1 (held (actual plan37 1 706))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node708 : Batch plan37 708 710 := .node 708 1 (held (actual plan37 1 708))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node710 : Batch plan37 710 712 := .node 710 1 (held (actual plan37 1 710))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node712 : Batch plan37 712 714 := .node 712 1 (held (actual plan37 1 712))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node714 : Batch plan37 714 716 := .node 714 1 (held (actual plan37 1 714))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node716 : Batch plan37 716 718 := .node 716 1 (held (actual plan37 1 716))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node718 : Batch plan37 718 720 := .node 718 1 (held (actual plan37 1 718))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node720 : Batch plan37 720 722 := .node 720 1 (held (actual plan37 1 720))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node722 : Batch plan37 722 724 := .node 722 1 (held (actual plan37 1 722))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node724 : Batch plan37 724 732 := .node 724 3 (held (actual plan37 3 724))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node732 : Batch plan37 732 740 := .node 732 3 (held (actual plan37 3 732))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node740 : Batch plan37 740 748 := .node 740 3 (held (actual plan37 3 740))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate10 : Batch plan37 680 748 :=
  (Batch.join (Batch.join (Batch.join (Batch.join node680 node684) (Batch.join node688 (Batch.join node692 node696))) (Batch.join (Batch.join node700 node702) (Batch.join node704 (Batch.join node706 node708)))) (Batch.join (Batch.join (Batch.join node710 node712) (Batch.join node714 (Batch.join node716 node718))) (Batch.join (Batch.join node720 node722) (Batch.join node724 (Batch.join node732 node740)))))
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the first power through the last occupied block. -/

namespace Astra.P37
noncomputable def source : Nat → Nat → Nat
  | 0 => panel 68 0 plate0
  | 1 => panel 68 1 plate1
  | 2 => panel 68 2 plate2
  | 3 => panel 68 3 plate3
  | 4 => panel 68 4 plate4
  | 5 => panel 68 5 plate5
  | 6 => panel 68 6 plate6
  | 7 => panel 68 7 plate7
  | 8 => panel 68 8 plate8
  | 9 => panel 68 9 plate9
  | 10 => panel 68 10 plate10
  | _ => fun _ => 0
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to retain checked compact first orders in single declarations. -/

namespace Astra.P37
def fee1 : Nat → Nat
  | 0 => 34
  | 1 => 128
  | 2 => 568
  | 3 => 2910
  | 4 => 14421
  | 5 => 70685
  | 6 => 347933
  | 7 => 1712982
  | 8 => 8431410
  | 9 => 41500535
  | 10 => 93012045
  | _ => 0
def key0 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root0 := held (precode 36 278528 (fee1 0) key0 (source 0 20))
def key1 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root1 := held (precode 36 278528 (fee1 1) key1 (source 1 20))
def key2 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root2 := held (precode 36 278528 (fee1 2) key2 (source 2 20))
def key3 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root3 := held (precode 36 278528 (fee1 3) key3 (source 3 20))
def key4 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root4 := held (precode 36 278528 (fee1 4) key4 (source 4 20))
def key5 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root5 := held (precode 36 278528 (fee1 5) key5 (source 5 20))
def key6 : Codec := ⟨1,18,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root6 := held (precode 36 278528 (fee1 6) key6 (source 6 20))
def key7 : Codec := ⟨2,9,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root7 := held (precode 36 278528 (fee1 7) key7 (source 7 20))
def key8 : Codec := ⟨3,6,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root8 := held (precode 36 278528 (fee1 8) key8 (source 8 20))
def key9 : Codec := ⟨4,5,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root9 := held (precode 36 278528 (fee1 9) key9 (source 9 20))
def key10 : Codec := ⟨5,4,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
noncomputable def root10 := held (precode 36 278528 (fee1 10) key10 (source 10 20))
noncomputable def load1 : Nat → Nat → Nat
  | 0,_ => key0.decode 36 278528 (root0.val-1)
  | 1,_ => key1.decode 36 278528 (root1.val-1)
  | 2,_ => key2.decode 36 278528 (root2.val-1)
  | 3,_ => key3.decode 36 278528 (root3.val-1)
  | 4,_ => key4.decode 36 278528 (root4.val-1)
  | 5,_ => key5.decode 36 278528 (root5.val-1)
  | 6,_ => key6.decode 36 278528 (root6.val-1)
  | 7,_ => key7.decode 36 278528 (root7.val-1)
  | 8,_ => key8.decode 36 278528 (root8.val-1)
  | 9,_ => key9.decode 36 278528 (root9.val-1)
  | 10,_ => key10.decode 36 278528 (root10.val-1)
  | _,_ => 0
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify all positive storage markers after freezing the root values. -/

namespace Astra.P37
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify each residue sum and its complete first weighted moment before use. -/

namespace Astra.P37
def initialValues : Nat → Nat
  | 0 => 0x39e3d00000000000000000001000000000000000320f400000000000000000001000000000000000415eb0000000000000000000100000000000000000000000000000000000000000000000000000000d7f40000000000000000000100000000000000000000000000000000000000000000000000000000eeb60000000000000000000100000000000000040f05000000000000000000010000000000000003f9e8000000000000000000020000000000000003597c000000000000000000010000000000000002f87d0000000000000000000100000000000000003cb90000000000000000000100000000000000019f3b0000000000000000000100000000000000000000000000000000000000000000000000000002545400000000000000000001000000000000000643890000000000000000000200000000000000027afb000000000000000000010000000000000001694f000000000000000000010000000000000000000000000000000000000000000000000000000535090000000000000000000200000000000000022b5b0000000000000000000100000000000000012ec20000000000000000000100000000000000057e4900000000000000000002000000000000000754f20000000000000000000200000000000000000000000000000000000000000000000000000003b655000000000000000000010000000000000003cd9c0000000000000000000100000000000000015658000000000000000000010000000000000000000000000000000000000000000000000000000246f10000000000000000000100000000000000000000000000000000000000000000000000000003720f000000000000000000020000000000000004010400000000000000000001000000000000000000000000000000000000000000000000000000029395000000000000000000010000000000000003506200000000000000000001
  | 1 => 0x7efeb0000000000000000000400000000000000065a3900000000000000000002000000000000000ced80000000000000000000050000000000000009af1000000000000000000004000000000000000dee28000000000000000000050000000000000007b9cc000000000000000000040000000000000008f74d00000000000000000004000000000000000d267b0000000000000000000500000000000000092cda00000000000000000003000000000000000b812e000000000000000000040000000000000009173e00000000000000000003000000000000000a8cd5000000000000000000040000000000000008a7e700000000000000000004000000000000000b6baa00000000000000000004000000000000000a8b32000000000000000000040000000000000003744700000000000000000001000000000000000b36e20000000000000000000500000000000000091ffd000000000000000000030000000000000005fbfc00000000000000000003000000000000000c0532000000000000000000040000000000000008815200000000000000000003000000000000000a24ea00000000000000000003000000000000000b8e260000000000000000000400000000000000071bcc00000000000000000003000000000000000744ba000000000000000000030000000000000009ae550000000000000000000300000000000000059e9d00000000000000000002000000000000000a2504000000000000000000040000000000000009f73d00000000000000000005000000000000000489fe0000000000000000000200000000000000134f2e00000000000000000006000000000000000b384b000000000000000000040000000000000006582a000000000000000000020000000000000005c39500000000000000000003000000000000000af77f000000000000000000040000000000000002e2f600000000000000000002
  | 2 => 0x2419f10000000000000000000f000000000000002692fb0000000000000000000f000000000000002a749f0000000000000000000f00000000000000355947000000000000000000130000000000000026cc770000000000000000000d000000000000002a9d460000000000000000000e000000000000002761280000000000000000000f000000000000002ceae900000000000000000010000000000000001faeac0000000000000000000d000000000000002d89330000000000000000001100000000000000251bed0000000000000000000e0000000000000027da610000000000000000000f00000000000000275d2a0000000000000000000d0000000000000028001a0000000000000000000f000000000000002b49f70000000000000000001100000000000000288ef300000000000000000010000000000000002418b20000000000000000000d00000000000000292ef3000000000000000000100000000000000031b92b000000000000000000120000000000000033bc960000000000000000001200000000000000243b440000000000000000000d0000000000000036342300000000000000000013000000000000002a2be40000000000000000000f000000000000003566dd00000000000000000013000000000000002e7775000000000000000000120000000000000025702d0000000000000000000f000000000000002fd57400000000000000000012000000000000002971850000000000000000000f000000000000002c01d900000000000000000011000000000000001f373c0000000000000000000d000000000000002b40c000000000000000000010000000000000003242a700000000000000000012000000000000002c160900000000000000000010000000000000002f2f270000000000000000001200000000000000228ac70000000000000000000f000000000000002b92f700000000000000000010
  | 3 => 0xd1d7c00000000000000000005100000000000000d9f9b80000000000000000005100000000000000d468570000000000000000005000000000000000d1ac240000000000000000004e00000000000000d938590000000000000000005300000000000000e429530000000000000000005400000000000000e27c650000000000000000005400000000000000c675430000000000000000004a00000000000000d220c80000000000000000005100000000000000d569af0000000000000000005100000000000000d32c170000000000000000005100000000000000e5baec0000000000000000005700000000000000d967fb0000000000000000005200000000000000db49650000000000000000005000000000000000d70b2d0000000000000000005000000000000000e017360000000000000000005400000000000000df67620000000000000000005600000000000000dd5db50000000000000000005100000000000000d8b69e0000000000000000005100000000000000dff9870000000000000000005200000000000000d602af0000000000000000005000000000000000d9c3fc0000000000000000004f00000000000000d6d5f20000000000000000005100000000000000d1bd410000000000000000004c00000000000000da69700000000000000000005100000000000000d64a560000000000000000005200000000000000d43fb10000000000000000004f00000000000000da08b50000000000000000005000000000000000d6c7760000000000000000005100000000000000dbc02a0000000000000000005200000000000000d8b9680000000000000000005200000000000000d6468a0000000000000000004d00000000000000d777ea0000000000000000005100000000000000d202ab0000000000000000004f00000000000000d1de6d0000000000000000004e00000000000000d7430400000000000000000051
  | 4 => 0x4291a9a00000000000000000190000000000000043e0f6300000000000000000195000000000000042d8d7100000000000000000192000000000000043311b80000000000000000019400000000000004241aa70000000000000000018e00000000000004217cd00000000000000000018e000000000000042429970000000000000000018f00000000000004375773000000000000000001960000000000000429974400000000000000000192000000000000041bff800000000000000000018d00000000000004378ecb00000000000000000193000000000000042d94a50000000000000000019100000000000004169e9c0000000000000000018b0000000000000434151500000000000000000193000000000000041d2f460000000000000000018e0000000000000429d62b0000000000000000018b000000000000042b7ffc0000000000000000018f0000000000000432dc67000000000000000001910000000000000439ff7400000000000000000195000000000000043009500000000000000000018e000000000000042bfe5f000000000000000001930000000000000422f1fd0000000000000000018d000000000000042f41a600000000000000000190000000000000042ab0c3000000000000000001910000000000000418d57d0000000000000000018a0000000000000429c1b1000000000000000001910000000000000430ce05000000000000000001940000000000000435556700000000000000000193000000000000041b0d760000000000000000018b0000000000000429302a0000000000000000018d000000000000043267b100000000000000000194000000000000041dc5550000000000000000018f000000000000041d4f790000000000000000018c00000000000004358d73000000000000000001990000000000000439cd66000000000000000001940000000000000437cba000000000000000000195
  | 5 => 0x14743412000000000000000007aa0000000000001476675d000000000000000007a60000000000001463b091000000000000000007a80000000000001465c6f8000000000000000007a6000000000000147feadb000000000000000007af000000000000147e3dd3000000000000000007af000000000000145ab30f000000000000000007a8000000000000146880e6000000000000000007a5000000000000147c8212000000000000000007af000000000000146c5166000000000000000007aa0000000000001478f8a5000000000000000007a9000000000000146c18b4000000000000000007a90000000000001473a31c000000000000000007ae00000000000014826266000000000000000007af000000000000146a124f000000000000000007ad00000000000014666379000000000000000007a800000000000014704627000000000000000007ab000000000000147db852000000000000000007a8000000000000148274b2000000000000000007ab000000000000147bc663000000000000000007ad0000000000001478ebfe000000000000000007af0000000000001477b8fd000000000000000007af0000000000001472d1e8000000000000000007aa00000000000014632cd4000000000000000007aa00000000000014602d0d000000000000000007aa0000000000001490b108000000000000000007b300000000000014699598000000000000000007a70000000000001478d96b000000000000000007ae000000000000147fae67000000000000000007b500000000000014934164000000000000000007b30000000000001464c375000000000000000007a400000000000014690d32000000000000000007a90000000000001480e17c000000000000000007b500000000000014728fe1000000000000000007a700000000000014764c51000000000000000007a8000000000000147a7563000000000000000007af
  | 6 => 0x64ba1098000000000000000025c200000000000064c63d8b000000000000000025c7000000000000648f050f000000000000000025ba00000000000064bb3f55000000000000000025c400000000000064a451a0000000000000000025bb00000000000064b3fe35000000000000000025c000000000000064a6222c000000000000000025c500000000000064a903dd000000000000000025c200000000000064bc5402000000000000000025c600000000000064c184c0000000000000000025c400000000000064baa769000000000000000025c200000000000064bafd84000000000000000025c700000000000064b475da000000000000000025bf00000000000064c4e132000000000000000025c600000000000064b6a8d4000000000000000025c600000000000064b0a8cb000000000000000025c500000000000064c8e4e4000000000000000025c700000000000064b66f4c000000000000000025c300000000000064aa7e26000000000000000025bd00000000000064bb1999000000000000000025c000000000000064b8b83e000000000000000025c000000000000064863574000000000000000025b700000000000064b6d65b000000000000000025c500000000000064bb1fa4000000000000000025c600000000000064c5f068000000000000000025c700000000000064a533fb000000000000000025ba000000000000649da53a000000000000000025ba00000000000064adfff0000000000000000025bf00000000000064a77afa000000000000000025bc000000000000649fa6bb000000000000000025b8000000000000649dbe41000000000000000025c300000000000064a852a3000000000000000025bf00000000000064a6f24d000000000000000025b800000000000064918df1000000000000000025b900000000000064b5b8c7000000000000000025c200000000000064cb91fd000000000000000025c5
  | 7 => 0x1efa397f20000000000000000b9db000000000001efafa6420000000000000000b9dc000000000001efac7d440000000000000000b9e8000000000001ef9936b10000000000000000b9d9000000000001efa079d90000000000000000b9dc000000000001efc9f6d80000000000000000b9e1000000000001efb6ebc50000000000000000b9e2000000000001efa1bf4c0000000000000000b9de000000000001efc26c690000000000000000b9e1000000000001efc65f2a0000000000000000b9e0000000000001efb296fd0000000000000000b9dd000000000001efd029460000000000000000b9e1000000000001ef957e9d0000000000000000b9d6000000000001efbbfba50000000000000000b9dc000000000001efba55de0000000000000000b9db000000000001efbd87760000000000000000b9e5000000000001efc8d3810000000000000000b9e0000000000001efaec9460000000000000000b9d6000000000001efa654680000000000000000b9db000000000001efb11fa10000000000000000b9df000000000001efb400d60000000000000000b9de000000000001efb022a90000000000000000b9e4000000000001efa380650000000000000000b9db000000000001efb6e90f0000000000000000b9e0000000000001efbda41a0000000000000000b9dd000000000001efafc59b0000000000000000b9de000000000001efaf0dcf0000000000000000b9e2000000000001efb0711a0000000000000000b9df000000000001efc405490000000000000000b9e2000000000001ef98e8c00000000000000000b9dc000000000001efb92c3a0000000000000000b9e6000000000001efd45ca50000000000000000b9e9000000000001efb1ebd20000000000000000b9e5000000000001ef94fdad0000000000000000b9dc000000000001efca28630000000000000000b9e2000000000001efa6ca540000000000000000b9d7
  | 8 => 0x987bba13b000000000000000392d600000000000987cabd5d000000000000000392da00000000000987ce9ec8000000000000000392dc00000000000987f183bc000000000000000392e800000000000987c11994000000000000000392da00000000000987d43787000000000000000392d900000000000987d2d973000000000000000392d800000000000987ef6f27000000000000000392e300000000000987b850cb000000000000000392d100000000000987fb11b5000000000000000392e10000000000098813daee000000000000000392ef000000000009879dec18000000000000000392c800000000000987cde041000000000000000392dc00000000000987d4a52c000000000000000392db00000000000987fff07a000000000000000392e400000000000987fe873e000000000000000392e200000000000987ddbd7e000000000000000392d900000000000987e63028000000000000000392e800000000000988232904000000000000000392f300000000000987ede6b2000000000000000392dd00000000000987d3a8a1000000000000000392da00000000000987ce40bd000000000000000392de00000000000987f45b6b000000000000000392e800000000000987e8ce2b000000000000000392de00000000000987c5122d000000000000000392d800000000000987b86d1a000000000000000392da00000000000987e282f5000000000000000392de00000000000987a4177a000000000000000392d300000000000987d00424000000000000000392d700000000000987d9803f000000000000000392e300000000000987fd6d4a000000000000000392e800000000000987efebbf000000000000000392dc00000000000987d9cc6a000000000000000392dc00000000000987d8f0d5000000000000000392e400000000000987e8995a000000000000000392dd00000000000987d96890000000000000000392dd
  | 9 => 0x2ee94f055d0000000000000011971e00000000002ee96219390000000000000011971f00000000002ee980055e0000000000000011972400000000002ee94ed1290000000000000011971500000000002ee96aa0ad0000000000000011972400000000002ee9c20bc10000000000000011973100000000002ee945d42e0000000000000011971800000000002ee95169980000000000000011971300000000002ee958424b0000000000000011971f00000000002ee95722ba0000000000000011970e00000000002ee93e3de30000000000000011970800000000002ee952b1970000000000000011972700000000002ee968d7ce0000000000000011972400000000002ee95839090000000000000011971a00000000002ee95547730000000000000011970c00000000002ee960a3c70000000000000011971400000000002ee94d83dc0000000000000011971600000000002ee94dd9e30000000000000011971000000000002ee95dd7930000000000000011970d00000000002ee95a12810000000000000011971700000000002ee95605cf0000000000000011971a00000000002ee97c703d0000000000000011972000000000002ee94ddd4b0000000000000011971000000000002ee93cca4c0000000000000011970e00000000002ee98591a50000000000000011972900000000002ee966dcf00000000000000011972600000000002ee944a0430000000000000011971300000000002ee968339a0000000000000011972600000000002ee94b26de0000000000000011971500000000002ee95201b10000000000000011971700000000002ee92ee0b30000000000000011970300000000002ee95093a80000000000000011970f00000000002ee95d53530000000000000011971e00000000002ee98700140000000000000011972300000000002ee933da550000000000000011970a00000000002ee940b3b400000000000000119714
  | 10 => 0x3ee52b9b5200000000000000276c6b00000000003ee52b7fba00000000000000276c6b00000000003ee5390fc000000000000000276c6600000000003ee5535f1900000000000000276c7a00000000003ee530b5ed00000000000000276c6d00000000003ee54c60a500000000000000276c6400000000003ee5584dd800000000000000276c7e00000000003ee532fd5000000000000000276c6e00000000003ee52d34a700000000000000276c7000000000003ee5373cb300000000000000276c7000000000003ee5626cf000000000000000276c8300000000003ee54dee9900000000000000276c7900000000003ee538da5500000000000000276c6e00000000003ee55cf34400000000000000276c7e00000000003ee54edd2600000000000000276c7800000000003ee536292800000000000000276c6c00000000003ee546dbe400000000000000276c7700000000003ee52db3fd00000000000000276c6e00000000003ee535042000000000000000276c6d00000000003ee52fa07900000000000000276c6d00000000003ee5429fb100000000000000276c7400000000003ee549179e00000000000000276c6e00000000003ee558c85400000000000000276c7e00000000003ee546003800000000000000276c7600000000003ee55bb43a00000000000000276c7300000000003ee53e67e100000000000000276c7000000000003ee5668cfa00000000000000276c8600000000003ee54d956600000000000000276c7a00000000003ee51cf1ed00000000000000276c6800000000003ee547834c00000000000000276c7700000000003ee54950a600000000000000276c8100000000003ee535a04100000000000000276c7100000000003ee5366ec400000000000000276c7100000000003ee546ac2e00000000000000276c6d00000000003ee56e705900000000000000276c9000000000003ee53f827800000000000000276c77
  | _ => 0
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply the branch selection lemma before instantiating the packed natural fields. -/

namespace Astra.P37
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
theorem branchEq : load1 = branches (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)) := by rfl
theorem branch0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 20 = a0 := rfl
theorem saved0 : load1 0 20 = key0.decode 36 278528 (root0.val-1) :=
  (congrFun (congrFun branchEq 0) 20).trans (branch0 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 20 = a1 := rfl
theorem saved1 : load1 1 20 = key1.decode 36 278528 (root1.val-1) :=
  (congrFun (congrFun branchEq 1) 20).trans (branch1 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 20 = a2 := rfl
theorem saved2 : load1 2 20 = key2.decode 36 278528 (root2.val-1) :=
  (congrFun (congrFun branchEq 2) 20).trans (branch2 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 20 = a3 := rfl
theorem saved3 : load1 3 20 = key3.decode 36 278528 (root3.val-1) :=
  (congrFun (congrFun branchEq 3) 20).trans (branch3 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 20 = a4 := rfl
theorem saved4 : load1 4 20 = key4.decode 36 278528 (root4.val-1) :=
  (congrFun (congrFun branchEq 4) 20).trans (branch4 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 20 = a5 := rfl
theorem saved5 : load1 5 20 = key5.decode 36 278528 (root5.val-1) :=
  (congrFun (congrFun branchEq 5) 20).trans (branch5 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 20 = a6 := rfl
theorem saved6 : load1 6 20 = key6.decode 36 278528 (root6.val-1) :=
  (congrFun (congrFun branchEq 6) 20).trans (branch6 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 20 = a7 := rfl
theorem saved7 : load1 7 20 = key7.decode 36 278528 (root7.val-1) :=
  (congrFun (congrFun branchEq 7) 20).trans (branch7 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 20 = a8 := rfl
theorem saved8 : load1 8 20 = key8.decode 36 278528 (root8.val-1) :=
  (congrFun (congrFun branchEq 8) 20).trans (branch8 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 20 = a9 := rfl
theorem saved9 : load1 9 20 = key9.decode 36 278528 (root9.val-1) :=
  (congrFun (congrFun branchEq 9) 20).trans (branch9 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branch10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 20 = a10 := rfl
theorem saved10 : load1 10 20 = key10.decode 36 278528 (root10.val-1) :=
  (congrFun (congrFun branchEq 10) 20).trans (branch10 (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)))
theorem branchPast (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) (i : Nat) (hi : 11 ≤ i) : branches a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 i 20 = 0 := by
  have : i = (i-11)+11 := by omega
  rw [this]
  rfl
theorem past (i : Nat) (hi : 11 ≤ i) : load1 i 20 = 0 :=
  (congrFun (congrFun branchEq i) 20).trans (branchPast (key0.decode 36 278528 (root0.val-1)) (key1.decode 36 278528 (root1.val-1)) (key2.decode 36 278528 (root2.val-1)) (key3.decode 36 278528 (root3.val-1)) (key4.decode 36 278528 (root4.val-1)) (key5.decode 36 278528 (root5.val-1)) (key6.decode 36 278528 (root6.val-1)) (key7.decode 36 278528 (root7.val-1)) (key8.decode 36 278528 (root8.val-1)) (key9.decode 36 278528 (root9.val-1)) (key10.decode 36 278528 (root10.val-1)) i hi)
end Astra.P37
end
