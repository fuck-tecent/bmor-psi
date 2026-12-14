import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeFirst

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to choose a primitive generator and a stationary prime mesh. -/

namespace Astra.P11
def plan11 : Spec := ⟨11,6,2629269,4,0x60307090a0508040201,[(15, 3), (16, 4), (17, 5), (18, 6), (7, 3), (8, 4), (9, 5), (10, 6), (11, 7), (12, 8), (13, 9), (14, 10)]⟩

end Astra.P11
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P11
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored0 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node0 : Batch plan11 0 32 := .node 0 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 0) stored0 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored32 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 32))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node32 : Batch plan11 32 64 := .node 32 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 32) stored32 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored64 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 64))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node64 : Batch plan11 64 96 := .node 64 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 64) stored64 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored96 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 96))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node96 : Batch plan11 96 128 := .node 96 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 96) stored96 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored128 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 128))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node128 : Batch plan11 128 160 := .node 128 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 128) stored128 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored160 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 160))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node160 : Batch plan11 160 192 := .node 160 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 160) stored160 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored192 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 192))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node192 : Batch plan11 192 224 := .node 192 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 192) stored192 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored224 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 224))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node224 : Batch plan11 224 240 := .node 224 4 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 224) stored224 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored240 := held (ensure (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 240))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node240 : Batch plan11 240 248 := .node 240 3 (liftChecked (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 240) stored240 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored248 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 248))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node248 : Batch plan11 248 252 := .node 248 2 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 248) stored248 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored252 := held (ensure (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 252))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node252 : Batch plan11 252 254 := .node 252 1 (liftChecked (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 252) stored252 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored254 := held (ensure (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 254))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node254 : Batch plan11 254 255 := .node 254 0 (liftChecked (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 254) stored254 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate0 : Batch plan11 0 255 :=
  (Batch.join (Batch.join (Batch.join node0 (Batch.join node32 node64)) (Batch.join node96 (Batch.join node128 node160))) (Batch.join (Batch.join node192 (Batch.join node224 node240)) (Batch.join node248 (Batch.join node252 node254))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored255 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 255))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node255 : Batch plan11 255 287 := .node 255 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 255) stored255 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored287 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 287))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node287 : Batch plan11 287 319 := .node 287 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 287) stored287 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored319 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 319))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node319 : Batch plan11 319 351 := .node 319 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 319) stored319 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored351 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 351))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node351 : Batch plan11 351 383 := .node 351 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 351) stored351 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored383 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 383))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node383 : Batch plan11 383 415 := .node 383 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 383) stored383 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored415 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 415))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node415 : Batch plan11 415 447 := .node 415 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 415) stored415 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored447 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 447))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node447 : Batch plan11 447 479 := .node 447 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 447) stored447 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored479 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 479))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node479 : Batch plan11 479 495 := .node 479 4 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 479) stored479 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored495 := held (ensure (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 495))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node495 : Batch plan11 495 503 := .node 495 3 (liftChecked (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 495) stored495 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored503 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 503))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node503 : Batch plan11 503 507 := .node 503 2 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 503) stored503 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored507 := held (ensure (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 507))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node507 : Batch plan11 507 509 := .node 507 1 (liftChecked (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 507) stored507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored509 := held (ensure (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 509))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node509 : Batch plan11 509 510 := .node 509 0 (liftChecked (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 509) stored509 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate1 : Batch plan11 255 510 :=
  (Batch.join (Batch.join (Batch.join node255 (Batch.join node287 node319)) (Batch.join node351 (Batch.join node383 node415))) (Batch.join (Batch.join node447 (Batch.join node479 node495)) (Batch.join node503 (Batch.join node507 node509))))
end Astra.P11
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P11
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored510 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 510))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node510 : Batch plan11 510 542 := .node 510 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 510) stored510 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored542 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 542))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node542 : Batch plan11 542 574 := .node 542 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 542) stored542 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored574 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 574))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node574 : Batch plan11 574 606 := .node 574 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 574) stored574 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored606 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 606))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node606 : Batch plan11 606 638 := .node 606 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 606) stored606 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored638 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 638))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node638 : Batch plan11 638 670 := .node 638 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 638) stored638 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored670 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 670))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node670 : Batch plan11 670 702 := .node 670 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 670) stored670 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored702 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 702))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node702 : Batch plan11 702 734 := .node 702 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 702) stored702 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored734 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 734))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node734 : Batch plan11 734 750 := .node 734 4 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 734) stored734 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored750 := held (ensure (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 750))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node750 : Batch plan11 750 758 := .node 750 3 (liftChecked (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 750) stored750 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored758 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 758))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node758 : Batch plan11 758 762 := .node 758 2 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 758) stored758 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored762 := held (ensure (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 762))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node762 : Batch plan11 762 764 := .node 762 1 (liftChecked (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 762) stored762 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored764 := held (ensure (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 764))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node764 : Batch plan11 764 765 := .node 764 0 (liftChecked (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 764) stored764 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate2 : Batch plan11 510 765 :=
  (Batch.join (Batch.join (Batch.join node510 (Batch.join node542 node574)) (Batch.join node606 (Batch.join node638 node670))) (Batch.join (Batch.join node702 (Batch.join node734 node750)) (Batch.join node758 (Batch.join node762 node764))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored765 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 765))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node765 : Batch plan11 765 797 := .node 765 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 765) stored765 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored797 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 797))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node797 : Batch plan11 797 829 := .node 797 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 797) stored797 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored829 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 829))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node829 : Batch plan11 829 861 := .node 829 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 829) stored829 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored861 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 861))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node861 : Batch plan11 861 893 := .node 861 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 861) stored861 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored893 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 893))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node893 : Batch plan11 893 925 := .node 893 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 893) stored893 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored925 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 925))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node925 : Batch plan11 925 957 := .node 925 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 925) stored925 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored957 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 957))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node957 : Batch plan11 957 989 := .node 957 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 957) stored957 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored989 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 989))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node989 : Batch plan11 989 1005 := .node 989 4 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 989) stored989 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1005 := held (ensure (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 1005))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1005 : Batch plan11 1005 1013 := .node 1005 3 (liftChecked (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 1005) stored1005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1013 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 1013))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1013 : Batch plan11 1013 1017 := .node 1013 2 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 1013) stored1013 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1017 := held (ensure (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 1017))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1017 : Batch plan11 1017 1019 := .node 1017 1 (liftChecked (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 1017) stored1017 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1019 := held (ensure (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 1019))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1019 : Batch plan11 1019 1020 := .node 1019 0 (liftChecked (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 1019) stored1019 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate3 : Batch plan11 765 1020 :=
  (Batch.join (Batch.join (Batch.join node765 (Batch.join node797 node829)) (Batch.join node861 (Batch.join node893 node925))) (Batch.join (Batch.join node957 (Batch.join node989 node1005)) (Batch.join node1013 (Batch.join node1017 node1019))))
end Astra.P11
end

section
/- Apache License 2.0. Based on @wanyank, @haor, @albertlong007 and the Astra prime pilot.
Codex, 2026-12-12. Modified to encode the actual columns in bounded order for convolution. -/

namespace Astra.P11
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1020 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1020))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1020 : Batch plan11 1020 1052 := .node 1020 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1020) stored1020 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1052 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1052))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1052 : Batch plan11 1052 1084 := .node 1052 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1052) stored1052 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1084 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1084))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1084 : Batch plan11 1084 1116 := .node 1084 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1084) stored1084 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1116 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1116))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1116 : Batch plan11 1116 1148 := .node 1116 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1116) stored1116 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1148 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1148))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1148 : Batch plan11 1148 1180 := .node 1148 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1148) stored1148 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1180 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1180))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1180 : Batch plan11 1180 1212 := .node 1180 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1180) stored1180 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1212 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1212))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1212 : Batch plan11 1212 1244 := .node 1212 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1212) stored1212 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1244 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 1244))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1244 : Batch plan11 1244 1260 := .node 1244 4 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 1244) stored1244 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1260 := held (ensure (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 1260))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1260 : Batch plan11 1260 1268 := .node 1260 3 (liftChecked (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 1260) stored1260 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1268 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 1268))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1268 : Batch plan11 1268 1272 := .node 1268 2 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 1268) stored1268 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1272 := held (ensure (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 1272))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1272 : Batch plan11 1272 1274 := .node 1272 1 (liftChecked (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 1272) stored1272 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1274 := held (ensure (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 1274))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1274 : Batch plan11 1274 1275 := .node 1274 0 (liftChecked (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 1274) stored1274 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate4 : Batch plan11 1020 1275 :=
  (Batch.join (Batch.join (Batch.join node1020 (Batch.join node1052 node1084)) (Batch.join node1116 (Batch.join node1148 node1180))) (Batch.join (Batch.join node1212 (Batch.join node1244 node1260)) (Batch.join node1268 (Batch.join node1272 node1274))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1275 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1275))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1275 : Batch plan11 1275 1307 := .node 1275 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1275) stored1275 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1307 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1307))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1307 : Batch plan11 1307 1339 := .node 1307 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1307) stored1307 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1339 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1339))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1339 : Batch plan11 1339 1371 := .node 1339 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1339) stored1339 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1371 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1371))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1371 : Batch plan11 1371 1403 := .node 1371 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1371) stored1371 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1403 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1403))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1403 : Batch plan11 1403 1435 := .node 1403 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1403) stored1403 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1435 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1435))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1435 : Batch plan11 1435 1467 := .node 1435 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1435) stored1435 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1467 := held (ensure (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1467))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1467 : Batch plan11 1467 1499 := .node 1467 5 (liftChecked (Archive.down8 1310720 8) (Archive.up8 1310720 8) (actual plan11 5 1467) stored1467 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1499 := held (ensure (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 1499))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1499 : Batch plan11 1499 1515 := .node 1499 4 (liftChecked (Archive.down8 655360 8) (Archive.up8 655360 8) (actual plan11 4 1499) stored1499 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1515 := held (ensure (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 1515))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1515 : Batch plan11 1515 1523 := .node 1515 3 (liftChecked (Archive.down8 327680 8) (Archive.up8 327680 8) (actual plan11 3 1515) stored1515 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1523 := held (ensure (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 1523))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1523 : Batch plan11 1523 1527 := .node 1523 2 (liftChecked (Archive.down8 163840 8) (Archive.up8 163840 8) (actual plan11 2 1523) stored1523 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1527 := held (ensure (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 1527))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1527 : Batch plan11 1527 1529 := .node 1527 1 (liftChecked (Archive.down8 81920 8) (Archive.up8 81920 8) (actual plan11 1 1527) stored1527 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def stored1529 := held (ensure (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 1529))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def node1529 : Batch plan11 1529 1530 := .node 1529 0 (liftChecked (Archive.down8 40960 8) (Archive.up8 40960 8) (actual plan11 0 1529) stored1529 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def plate5 : Batch plan11 1275 1530 :=
  (Batch.join (Batch.join (Batch.join node1275 (Batch.join node1307 node1339)) (Batch.join node1371 (Batch.join node1403 node1435))) (Batch.join (Batch.join node1467 (Batch.join node1499 node1515)) (Batch.join node1523 (Batch.join node1527 node1529))))
end Astra.P11
end
