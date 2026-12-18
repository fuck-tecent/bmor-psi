import Conjectures.OddPerfect.ZelinskyZ11.Z11Set33Part2

namespace Z11

private def codess5_23_59_76 (p : ℕ) : ℕ :=
  let x := p / 20355
  (pick x 459659
    (pick x 455459
    (pick x 453007
    (pick x 452261 0x12ee98ad0e432190c86422110500b7a 0x72110702b6837d06422060b2190883026419)
    (pick x 453727 0xe7359a452190c8443001d2819 0xc4a3d7804ba4a419))
    (pick x 455963
    (pick x 455621 0x2245219088441c028265e6ce819 0x39148642211088444c01569c3c86419)
    (pick x 457441 0x43287f2c22419
    (pick x 458431 0x1b19bb06ed02ba819 0xd2d4690c864321108810a7760b))))
    (pick x 467461
    (pick x 462317
    (pick x 459917 0x33eb62ea825d4a472190c8642206019 0x38faf49a4220a0dc94212a3e419)
    (pick x 464041 0x1ab7b8b30990e419
    (pick x 467069 0xcfa7b05c8da247229088442206019 0xc111f022504408257e819)))
    (pick x 473821
    (pick x 471397 0xe48d844084191c5899e819 0x27ea1fd4236a52991c844220a019)
    (pick x 485579 0xeb559a4b23908858073f4b
    (pick x 494321 0x15451a8e09fa819 0x1868b09f8d845a44844080526819)))))

set_option maxHeartbeats 1200000 in
lemma s5_23_59_76 : segment 20355 20416 59 1 613 727 :=
  segment_ok 1024 codess5_23_59_76 (by decide +kernel)

set_option maxHeartbeats 1200000 in
lemma s5_23_59_78 : segment 20355 20416 59 1 727 937 :=
  segment_ok 1024 (fun _ => 0) (by decide +kernel)

set_option maxHeartbeats 1200000 in
lemma s5_23_59_79 : segment 20355 20416 59 1 937 1339 :=
  segment_ok 1024 (fun _ => 0) (by decide +kernel)

lemma clear_5_23_59 : cleared 5 23 59 :=
  finished (joinSegment (joinSegment (joinSegment (joinSegment s5_23_59_0 s5_23_59_30) (joinSegment s5_23_59_31 (joinSegment s5_23_59_38 s5_23_59_39))) (joinSegment (joinSegment s5_23_59_46 (joinSegment s5_23_59_47 s5_23_59_52)) (joinSegment s5_23_59_53 (joinSegment s5_23_59_57 s5_23_59_58)))) (joinSegment (joinSegment (joinSegment s5_23_59_60 s5_23_59_62) (joinSegment s5_23_59_64 (joinSegment s5_23_59_66 s5_23_59_68))) (joinSegment (joinSegment s5_23_59_70 (joinSegment s5_23_59_72 s5_23_59_74)) (joinSegment s5_23_59_76 (joinSegment s5_23_59_78 s5_23_59_79)))))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Z11
