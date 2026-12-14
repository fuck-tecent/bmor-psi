import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms47P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms43P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms29P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows41
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P13
def plan13 : Spec := ⟨13,7,2253659,4,0x70a05090b0c060308040201,[(15, 3), (16, 4), (17, 5), (18, 6), (7, 3), (8, 4), (9, 5), (10, 6), (11, 7), (12, 8), (13, 9), (14, 10)]⟩

end Astra.P13
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan13 0 32 := .node 0 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 0) stored0 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan13 32 64 := .node 32 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 32) stored32 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan13 64 96 := .node 64 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 64) stored64 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan13 96 128 := .node 96 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 96) stored96 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan13 128 160 := .node 128 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 128) stored128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored160 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node160 : Batch plan13 160 192 := .node 160 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 160) stored160 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan13 192 208 := .node 192 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 192) stored192 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored208 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 208))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node208 : Batch plan13 208 210 := .node 208 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 208) stored208 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored210 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 210))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node210 : Batch plan13 210 211 := .node 210 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 210) stored210 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan13 0 211 :=
  (Batch.join (Batch.join (Batch.join node0 node32) (Batch.join node64 node96)) (Batch.join (Batch.join node128 node160) (Batch.join node192 (Batch.join node208 node210))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored211 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 211))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node211 : Batch plan13 211 243 := .node 211 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 211) stored211 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored243 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 243))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node243 : Batch plan13 243 275 := .node 243 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 243) stored243 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored275 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 275))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node275 : Batch plan13 275 307 := .node 275 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 275) stored275 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored307 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 307))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node307 : Batch plan13 307 339 := .node 307 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 307) stored307 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored339 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 339))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node339 : Batch plan13 339 371 := .node 339 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 339) stored339 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored371 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 371))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node371 : Batch plan13 371 403 := .node 371 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 371) stored371 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored403 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 403))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node403 : Batch plan13 403 419 := .node 403 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 403) stored403 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored419 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 419))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node419 : Batch plan13 419 421 := .node 419 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 419) stored419 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored421 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 421))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node421 : Batch plan13 421 422 := .node 421 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 421) stored421 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan13 211 422 :=
  (Batch.join (Batch.join (Batch.join node211 node243) (Batch.join node275 node307)) (Batch.join (Batch.join node339 node371) (Batch.join node403 (Batch.join node419 node421))))
end Astra.P13
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored422 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 422))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node422 : Batch plan13 422 454 := .node 422 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 422) stored422 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored454 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 454))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node454 : Batch plan13 454 486 := .node 454 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 454) stored454 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored486 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 486))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node486 : Batch plan13 486 518 := .node 486 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 486) stored486 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored518 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 518))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node518 : Batch plan13 518 550 := .node 518 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 518) stored518 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored550 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 550))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node550 : Batch plan13 550 582 := .node 550 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 550) stored550 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored582 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 582))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node582 : Batch plan13 582 614 := .node 582 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 582) stored582 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored614 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 614))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node614 : Batch plan13 614 630 := .node 614 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 614) stored614 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored630 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 630))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node630 : Batch plan13 630 632 := .node 630 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 630) stored630 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored632 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 632))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node632 : Batch plan13 632 633 := .node 632 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 632) stored632 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan13 422 633 :=
  (Batch.join (Batch.join (Batch.join node422 node454) (Batch.join node486 node518)) (Batch.join (Batch.join node550 node582) (Batch.join node614 (Batch.join node630 node632))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored633 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 633))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node633 : Batch plan13 633 665 := .node 633 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 633) stored633 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored665 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 665))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node665 : Batch plan13 665 697 := .node 665 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 665) stored665 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored697 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 697))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node697 : Batch plan13 697 729 := .node 697 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 697) stored697 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored729 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 729))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node729 : Batch plan13 729 761 := .node 729 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 729) stored729 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored761 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 761))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node761 : Batch plan13 761 793 := .node 761 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 761) stored761 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored793 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 793))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node793 : Batch plan13 793 825 := .node 793 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 793) stored793 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored825 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 825))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node825 : Batch plan13 825 841 := .node 825 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 825) stored825 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored841 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 841))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node841 : Batch plan13 841 843 := .node 841 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 841) stored841 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored843 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 843))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node843 : Batch plan13 843 844 := .node 843 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 843) stored843 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan13 633 844 :=
  (Batch.join (Batch.join (Batch.join node633 node665) (Batch.join node697 node729)) (Batch.join (Batch.join node761 node793) (Batch.join node825 (Batch.join node841 node843))))
end Astra.P13
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P13
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored844 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 844))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node844 : Batch plan13 844 876 := .node 844 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 844) stored844 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored876 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 876))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node876 : Batch plan13 876 908 := .node 876 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 876) stored876 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored908 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 908))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node908 : Batch plan13 908 940 := .node 908 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 908) stored908 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored940 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 940))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node940 : Batch plan13 940 972 := .node 940 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 940) stored940 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored972 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 972))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node972 : Batch plan13 972 1004 := .node 972 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 972) stored972 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1004 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1004))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1004 : Batch plan13 1004 1036 := .node 1004 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1004) stored1004 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1036 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1036))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1036 : Batch plan13 1036 1052 := .node 1036 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1036) stored1036 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1052 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1052))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1052 : Batch plan13 1052 1054 := .node 1052 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1052) stored1052 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1054 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1054))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1054 : Batch plan13 1054 1055 := .node 1054 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1054) stored1054 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan13 844 1055 :=
  (Batch.join (Batch.join (Batch.join node844 node876) (Batch.join node908 node940)) (Batch.join (Batch.join node972 node1004) (Batch.join node1036 (Batch.join node1052 node1054))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1055 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1055))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1055 : Batch plan13 1055 1087 := .node 1055 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1055) stored1055 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1087 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1087))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1087 : Batch plan13 1087 1119 := .node 1087 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1087) stored1087 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1119 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1119))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1119 : Batch plan13 1119 1151 := .node 1119 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1119) stored1119 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1151 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1151))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1151 : Batch plan13 1151 1183 := .node 1151 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1151) stored1151 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1183 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1183))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1183 : Batch plan13 1183 1215 := .node 1183 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1183) stored1183 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1215 := held (ensure (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1215))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1215 : Batch plan13 1215 1247 := .node 1215 5 (liftChecked (Archive.down8 1572864 8) (Archive.up8 1572864 8) (actual plan13 5 1215) stored1215 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1247 := held (ensure (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1247))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1247 : Batch plan13 1247 1263 := .node 1247 4 (liftChecked (Archive.down8 786432 8) (Archive.up8 786432 8) (actual plan13 4 1247) stored1247 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1263 := held (ensure (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1263))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1263 : Batch plan13 1263 1265 := .node 1263 1 (liftChecked (Archive.down8 98304 8) (Archive.up8 98304 8) (actual plan13 1 1263) stored1263 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1265 := held (ensure (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1265))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1265 : Batch plan13 1265 1266 := .node 1265 0 (liftChecked (Archive.down8 49152 8) (Archive.up8 49152 8) (actual plan13 0 1265) stored1265 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan13 1055 1266 :=
  (Batch.join (Batch.join (Batch.join node1055 node1087) (Batch.join node1119 node1151)) (Batch.join (Batch.join node1183 node1215) (Batch.join node1247 (Batch.join node1263 node1265))))
end Astra.P13
end
