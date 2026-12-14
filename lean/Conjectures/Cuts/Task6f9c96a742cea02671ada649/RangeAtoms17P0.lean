import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows43
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P17
def plan17 : Spec := ⟨17,9,1752846,5,0x6020c0407080e100b0f050d0a090301,[(15, 3), (16, 4), (17, 5), (18, 6), (19, 7), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (13, 10), (14, 11), (13, 12), (14, 13)]⟩

end Astra.P17
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan17 0 32 := .node 0 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 0) stored0 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan17 32 64 := .node 32 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 32) stored32 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan17 64 96 := .node 64 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 64) stored64 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan17 96 128 := .node 96 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 96) stored96 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan17 128 144 := .node 128 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 128) stored128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored144 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 144))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node144 : Batch plan17 144 152 := .node 144 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 144) stored144 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored152 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 152))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node152 : Batch plan17 152 156 := .node 152 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 152) stored152 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan17 0 156 :=
  (Batch.join (Batch.join node0 (Batch.join node32 node64)) (Batch.join (Batch.join node96 node128) (Batch.join node144 node152)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored156 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 156))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node156 : Batch plan17 156 188 := .node 156 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 156) stored156 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored188 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 188))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node188 : Batch plan17 188 220 := .node 188 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 188) stored188 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored220 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 220))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node220 : Batch plan17 220 252 := .node 220 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 220) stored220 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored252 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 252))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node252 : Batch plan17 252 284 := .node 252 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 252) stored252 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored284 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 284))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node284 : Batch plan17 284 300 := .node 284 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 284) stored284 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored300 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 300))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node300 : Batch plan17 300 308 := .node 300 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 300) stored300 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored308 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 308))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node308 : Batch plan17 308 312 := .node 308 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 308) stored308 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan17 156 312 :=
  (Batch.join (Batch.join node156 (Batch.join node188 node220)) (Batch.join (Batch.join node252 node284) (Batch.join node300 node308)))
end Astra.P17
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored312 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 312))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node312 : Batch plan17 312 344 := .node 312 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 312) stored312 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored344 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 344))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node344 : Batch plan17 344 376 := .node 344 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 344) stored344 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored376 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 376))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node376 : Batch plan17 376 408 := .node 376 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 376) stored376 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored408 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 408))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node408 : Batch plan17 408 440 := .node 408 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 408) stored408 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored440 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 440))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node440 : Batch plan17 440 456 := .node 440 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 440) stored440 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored456 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 456))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node456 : Batch plan17 456 464 := .node 456 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 456) stored456 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored464 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 464))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node464 : Batch plan17 464 468 := .node 464 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 464) stored464 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan17 312 468 :=
  (Batch.join (Batch.join node312 (Batch.join node344 node376)) (Batch.join (Batch.join node408 node440) (Batch.join node456 node464)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored468 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 468))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node468 : Batch plan17 468 500 := .node 468 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 468) stored468 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored500 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 500))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node500 : Batch plan17 500 532 := .node 500 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 500) stored500 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored532 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 532))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node532 : Batch plan17 532 564 := .node 532 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 532) stored532 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored564 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 564))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node564 : Batch plan17 564 596 := .node 564 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 564) stored564 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored596 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 596))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node596 : Batch plan17 596 612 := .node 596 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 596) stored596 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored612 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 612))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node612 : Batch plan17 612 620 := .node 612 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 612) stored612 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored620 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 620))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node620 : Batch plan17 620 624 := .node 620 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 620) stored620 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan17 468 624 :=
  (Batch.join (Batch.join node468 (Batch.join node500 node532)) (Batch.join (Batch.join node564 node596) (Batch.join node612 node620)))
end Astra.P17
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P17
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored624 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 624))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node624 : Batch plan17 624 656 := .node 624 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 624) stored624 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored656 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 656))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node656 : Batch plan17 656 688 := .node 656 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 656) stored656 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored688 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 688))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node688 : Batch plan17 688 720 := .node 688 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 688) stored688 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored720 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 720))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node720 : Batch plan17 720 752 := .node 720 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 720) stored720 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored752 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 752))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node752 : Batch plan17 752 768 := .node 752 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 752) stored752 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored768 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 768))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node768 : Batch plan17 768 776 := .node 768 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 768) stored768 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored776 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 776))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node776 : Batch plan17 776 780 := .node 776 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 776) stored776 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan17 624 780 :=
  (Batch.join (Batch.join node624 (Batch.join node656 node688)) (Batch.join (Batch.join node720 node752) (Batch.join node768 node776)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored780 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 780))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node780 : Batch plan17 780 812 := .node 780 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 780) stored780 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored812 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 812))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node812 : Batch plan17 812 844 := .node 812 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 812) stored812 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored844 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 844))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node844 : Batch plan17 844 876 := .node 844 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 844) stored844 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored876 := held (ensure (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 876))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node876 : Batch plan17 876 908 := .node 876 5 (liftChecked (Archive.down8 2097152 8) (Archive.up8 2097152 8) (actual plan17 5 876) stored876 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored908 := held (ensure (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 908))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node908 : Batch plan17 908 924 := .node 908 4 (liftChecked (Archive.down8 1048576 8) (Archive.up8 1048576 8) (actual plan17 4 908) stored908 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored924 := held (ensure (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 924))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node924 : Batch plan17 924 932 := .node 924 3 (liftChecked (Archive.down8 524288 8) (Archive.up8 524288 8) (actual plan17 3 924) stored924 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored932 := held (ensure (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 932))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node932 : Batch plan17 932 936 := .node 932 2 (liftChecked (Archive.down8 262144 8) (Archive.up8 262144 8) (actual plan17 2 932) stored932 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan17 780 936 :=
  (Batch.join (Batch.join node780 (Batch.join node812 node844)) (Batch.join (Batch.join node876 node908) (Batch.join node924 node932)))
end Astra.P17
end
