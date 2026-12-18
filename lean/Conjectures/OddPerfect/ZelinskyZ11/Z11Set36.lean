import Conjectures.OddPerfect.ZelinskyZ11.Z11Set36Part2

namespace Z11

private def codess5_17_463_120 (p : ℕ) : ℕ :=
  let x := p / 118065
  (pick x 1330181
    (pick x 1318531
    (pick x 1313801
    (pick x 1309261 0xdda4c8e4522908870103a0b1a419 0xc8a1c8442211088186174190881836482bb2419)
    (pick x 1314931 0x1a4b21102037d956135afe419
    (pick x 1315879 0x83ff611050122ad67f4a26419 0x26e8d269088108e9418a820d04408080e819)))
    (pick x 1325809
    (pick x 1322353 0x190c864221106006c3e3b06812a819
    (pick x 1322879 0x78e822043222b75e04ee819 0xf77fd9d21edd2190c84408089e819))
    (pick x 1327687 0xf7eb0c8442c048108db55950642204019
    (pick x 1329401 0xada377080db629088108e419 0x253eb0630586432110200d2a6a419))))
    (pick x 1337939
    (pick x 1335181
    (pick x 1330661 0x13ad1a4321108844220a01907f86036e819
    (pick x 1335049 0x21d4e90884422060177bb4c3d52419 0x591c8442204036505e2e51219088981a419))
    (pick x 1335923 0x224b2190889814625b0575012e819
    (pick x 1336739 0x1853a472110881002f60df1b419 0x1f11b0c86422160c1012c79706c19)))
    (pick x 1359577
    (pick x 1343297 0x1af7ef8202a52991c8e4221108844220c019
    (pick x 1357663 0xed4253353289148a42204019 0x1ada10140a6932190c86432190c8442204019))
    (pick x 1367251 0x86a0674e9748e4220e0222200c676d48d1a419
    (pick x 1371527 0x28dcb6ad4990c84422110885803a50112819 0xa249daeda2c844220430c362c19)))))

set_option maxHeartbeats 1200000 in
lemma s5_17_463_120 : segment 118065 118272 463 1 1063 1109 :=
  segment_ok 1024 codess5_17_463_120 (by decide +kernel)

private def codess5_17_463_122 (p : ℕ) : ℕ :=
  let x := p / 118065
  (pick x 1332581
    (pick x 1323037
    (pick x 1316383 0x3a432110f1224c7628da26419 0x37df60e40b1a34b9348642211088442211088384a419)
    (pick x 1325879 0x70506432110884422110a008db16f009a52c19 0x1491b04343914844085647219088382e419))
    (pick x 1369477
    (pick x 1356307 0x390cb4ca251239088440801169a96a419 0x442204052110881002477b73250116819)
    (pick x 1371833 0xfd5564321108844221108844220e03ed07da14864220c0e93a419 0x25c53e512892c844187322819)))

set_option maxHeartbeats 1200000 in
lemma s5_17_463_122 : segment 118065 118272 463 1 1109 1217 :=
  segment_ok 1024 codess5_17_463_122 (by decide +kernel)

private def codess5_17_463_124 (_p : ℕ) : ℕ :=
  0x3f4d1a43211030288a0455018a819

set_option maxHeartbeats 1200000 in
lemma s5_17_463_124 : segment 118065 118272 463 1 1217 1307 :=
  segment_ok 1024 codess5_17_463_124 (by decide +kernel)

set_option maxHeartbeats 1200000 in
lemma s5_17_463_126 : segment 118065 118272 463 1 1307 1483 :=
  segment_ok 1024 (fun _ => 0) (by decide +kernel)

set_option maxHeartbeats 1200000 in
lemma s5_17_463_127 : segment 118065 118272 463 1 1483 1619 :=
  segment_ok 1024 (fun _ => 0) (by decide +kernel)

set_option maxHeartbeats 1200000 in
lemma s5_17_463_128 : segment 118065 118272 463 1 1619 1913 :=
  segment_ok 1024 (fun _ => 0) (by decide +kernel)

set_option maxHeartbeats 1200000 in
lemma s5_17_463_129 : segment 118065 118272 463 1 1913 2286 :=
  segment_ok 1024 (fun _ => 0) (by decide +kernel)

lemma clear_5_17_463 : cleared 5 17 463 :=
  finished (joinSegment (joinSegment (joinSegment (joinSegment (joinSegment s5_17_463_0 s5_17_463_39) (joinSegment s5_17_463_40 s5_17_463_53)) (joinSegment (joinSegment s5_17_463_54 s5_17_463_63) (joinSegment s5_17_463_64 (joinSegment s5_17_463_71 s5_17_463_72)))) (joinSegment (joinSegment (joinSegment s5_17_463_77 s5_17_463_78) (joinSegment s5_17_463_82 s5_17_463_83)) (joinSegment (joinSegment s5_17_463_87 s5_17_463_88) (joinSegment s5_17_463_90 (joinSegment s5_17_463_92 s5_17_463_94))))) (joinSegment (joinSegment (joinSegment (joinSegment s5_17_463_96 s5_17_463_98) (joinSegment s5_17_463_100 s5_17_463_102)) (joinSegment (joinSegment s5_17_463_104 s5_17_463_106) (joinSegment s5_17_463_108 (joinSegment s5_17_463_110 s5_17_463_112)))) (joinSegment (joinSegment (joinSegment s5_17_463_114 s5_17_463_116) (joinSegment s5_17_463_118 (joinSegment s5_17_463_120 s5_17_463_122))) (joinSegment (joinSegment s5_17_463_124 s5_17_463_126) (joinSegment s5_17_463_127 (joinSegment s5_17_463_128 s5_17_463_129))))))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Z11
