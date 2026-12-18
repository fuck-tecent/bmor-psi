import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsS1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsS2
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsS3
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsS4

noncomputable section
namespace MaxTerm513
open Packed Box

set_option maxHeartbeats 5000000 in
def bS0 : Subdivision specS :=
  .box (degrees 0 0) (degrees 128 128) (squareData yS0 yS16 yS1 yS17) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS1 : Subdivision specS :=
  .box (degrees 0 128) (degrees 128 192) (squareData yS1 yS17 yS2 yS18) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS2 : Subdivision specS :=
  .box (degrees 0 192) (degrees 128 256) (squareData yS2 yS18 yS3 yS19) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS3 : Subdivision specS :=
  .box (degrees 128 128) (degrees 192 192) (squareData yS17 yS31 yS18 yS32) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS4 : Subdivision specS :=
  .box (degrees 128 192) (degrees 192 256) (squareData yS18 yS32 yS19 yS33) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS5 : Subdivision specS :=
  .box (degrees 192 192) (degrees 256 256) (squareData yS32 yS48 yS33 yS49) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS6 : Subdivision specS :=
  .box (degrees 0 256) (degrees 128 320) (squareData yS3 yS19 yS4 yS20) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS7 : Subdivision specS :=
  .box (degrees 0 320) (degrees 64 384) (squareData yS4 yS14 yS5 yS15) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS8 : Subdivision specS :=
  .box (degrees 64 320) (degrees 128 384) (squareData yS14 yS20 yS15 yS22) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS9 : Subdivision specS :=
  .box (degrees 128 256) (degrees 192 320) (squareData yS19 yS33 yS20 yS35) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS10 : Subdivision specS :=
  .box (degrees 192 256) (degrees 256 288) (squareData yS33 yS49 yS34 yS50) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS11 : Subdivision specS :=
  .box (degrees 192 288) (degrees 224 320) (squareData yS34 yS43 yS35 yS44) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS12 : Subdivision specS :=
  .box (degrees 224 288) (degrees 256 320) (squareData yS43 yS50 yS44 yS51) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS13 : Subdivision specS :=
  .box (degrees 128 320) (degrees 192 352) (squareData yS20 yS35 yS21 yS36) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS14 : Subdivision specS :=
  .box (degrees 128 352) (degrees 192 384) (squareData yS21 yS36 yS22 yS37) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS15 : Subdivision specS :=
  .box (degrees 192 320) (degrees 256 352) (squareData yS35 yS51 yS36 yS52) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS16 : Subdivision specS :=
  .box (degrees 192 352) (degrees 224 384) (squareData yS36 yS45 yS37 yS46) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS17 : Subdivision specS :=
  .box (degrees 224 352) (degrees 256 384) (squareData yS45 yS52 yS46 yS53) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS18 : Subdivision specS :=
  .box (degrees 0 384) (degrees 128 448) (squareData yS5 yS22 yS6 yS23) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS19 : Subdivision specS :=
  .box (degrees 0 448) (degrees 128 512) (squareData yS6 yS23 yS7 yS24) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS20 : Subdivision specS :=
  .box (degrees 128 384) (degrees 192 448) (squareData yS22 yS37 yS23 yS39) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS21 : Subdivision specS :=
  .box (degrees 192 384) (degrees 224 416) (squareData yS37 yS46 yS38 yS47) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS22 : Subdivision specS :=
  .box (degrees 224 384) (degrees 256 416) (squareData yS46 yS53 yS47 yS54) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS23 : Subdivision specS :=
  .box (degrees 192 416) (degrees 256 448) (squareData yS38 yS54 yS39 yS55) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS24 : Subdivision specS :=
  .box (degrees 128 448) (degrees 192 512) (squareData yS23 yS39 yS24 yS41) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS25 : Subdivision specS :=
  .box (degrees 192 448) (degrees 256 480) (squareData yS39 yS55 yS40 yS56) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS26 : Subdivision specS :=
  .box (degrees 192 480) (degrees 256 512) (squareData yS40 yS56 yS41 yS57) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS27 : Subdivision specS :=
  .box (degrees 256 256) (degrees 288 288) (squareData yS49 yS65 yS50 yS66) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS28 : Subdivision specS :=
  .box (degrees 256 288) (degrees 288 320) (squareData yS50 yS66 yS51 yS67) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS29 : Subdivision specS :=
  .box (degrees 288 288) (degrees 320 320) (squareData yS66 yS71 yS67 yS72) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS30 : Subdivision specS :=
  .box (degrees 256 320) (degrees 288 352) (squareData yS51 yS67 yS52 yS68) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS31 : Subdivision specS :=
  .box (degrees 288 320) (degrees 320 352) (squareData yS67 yS72 yS68 yS73) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS32 : Subdivision specS :=
  .box (degrees 256 352) (degrees 288 384) (squareData yS52 yS68 yS53 yS69) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS33 : Subdivision specS :=
  .box (degrees 288 352) (degrees 320 384) (squareData yS68 yS73 yS69 yS74) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS34 : Subdivision specS :=
  .box (degrees 320 320) (degrees 352 352) (squareData yS72 yS80 yS73 yS81) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS35 : Subdivision specS :=
  .box (degrees 320 352) (degrees 352 384) (squareData yS73 yS81 yS74 yS82) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS36 : Subdivision specS :=
  .box (degrees 352 352) (degrees 384 384) (squareData yS81 yS84 yS82 yS85) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS37 : Subdivision specS :=
  .box (degrees 256 384) (degrees 288 416) (squareData yS53 yS69 yS54 yS70) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS38 : Subdivision specS :=
  .box (degrees 288 384) (degrees 320 416) (squareData yS69 yS74 yS70 yS75) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS39 : Subdivision specS :=
  .box (degrees 256 416) (degrees 320 448) (squareData yS54 yS75 yS55 yS76) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS40 : Subdivision specS :=
  .box (degrees 320 384) (degrees 352 416) (squareData yS74 yS82 yS75 yS83) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS41 : Subdivision specS :=
  .box (degrees 352 384) (degrees 384 416) (squareData yS82 yS85 yS83 yS86) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS42 : Subdivision specS :=
  .box (degrees 320 416) (degrees 384 448) (squareData yS75 yS86 yS76 yS87) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS43 : Subdivision specS :=
  .box (degrees 256 448) (degrees 320 480) (squareData yS55 yS76 yS56 yS77) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS44 : Subdivision specS :=
  .box (degrees 256 480) (degrees 320 512) (squareData yS56 yS77 yS57 yS78) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS45 : Subdivision specS :=
  .box (degrees 320 448) (degrees 384 512) (squareData yS76 yS87 yS78 yS88) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS46 : Subdivision specS :=
  .box (degrees 384 384) (degrees 448 448) (squareData yS85 yS94 yS87 yS95) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS47 : Subdivision specS :=
  .box (degrees 384 448) (degrees 448 512) (squareData yS87 yS95 yS88 yS96) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS48 : Subdivision specS :=
  .box (degrees 448 448) (degrees 512 512) (squareData yS95 yS97 yS96 yS98) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS49 : Subdivision specS :=
  .box (degrees 0 512) (degrees 128 576) (squareData yS7 yS24 yS8 yS25) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS50 : Subdivision specS :=
  .box (degrees 0 576) (degrees 128 640) (squareData yS8 yS25 yS9 yS26) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS51 : Subdivision specS :=
  .box (degrees 128 512) (degrees 192 576) (squareData yS24 yS41 yS25 yS42) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS52 : Subdivision specS :=
  .box (degrees 192 512) (degrees 256 576) (squareData yS41 yS57 yS42 yS58) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS53 : Subdivision specS :=
  .box (degrees 128 576) (degrees 256 640) (squareData yS25 yS58 yS26 yS59) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS54 : Subdivision specS :=
  .box (degrees 0 640) (degrees 128 768) (squareData yS9 yS26 yS10 yS28) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS55 : Subdivision specS :=
  .box (degrees 128 640) (degrees 256 704) (squareData yS26 yS59 yS27 yS60) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS56 : Subdivision specS :=
  .box (degrees 128 704) (degrees 256 768) (squareData yS27 yS60 yS28 yS61) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS57 : Subdivision specS :=
  .box (degrees 0 768) (degrees 128 896) (squareData yS10 yS28 yS11 yS29) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS58 : Subdivision specS :=
  .box (degrees 128 768) (degrees 256 896) (squareData yS28 yS61 yS29 yS62) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS59 : Subdivision specS :=
  .box (degrees 0 896) (degrees 128 960) (squareData yS11 yS29 yS12 yS30) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS60 : Subdivision specS :=
  .box (degrees 128 896) (degrees 256 960) (squareData yS29 yS62 yS30 yS63) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS61 : Subdivision specS :=
  .box (degrees 0 960) (degrees 256 1024) (squareData yS12 yS63 yS13 yS64) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS62 : Subdivision specS :=
  .box (degrees 256 512) (degrees 320 576) (squareData yS57 yS78 yS58 yS79) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS63 : Subdivision specS :=
  .box (degrees 320 512) (degrees 384 576) (squareData yS78 yS88 yS79 yS89) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS64 : Subdivision specS :=
  .box (degrees 256 576) (degrees 384 640) (squareData yS58 yS89 yS59 yS90) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS65 : Subdivision specS :=
  .box (degrees 384 512) (degrees 512 576) (squareData yS88 yS98 yS89 yS99) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS66 : Subdivision specS :=
  .box (degrees 384 576) (degrees 512 640) (squareData yS89 yS99 yS90 yS100) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS67 : Subdivision specS :=
  .box (degrees 256 640) (degrees 384 704) (squareData yS59 yS90 yS60 yS91) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS68 : Subdivision specS :=
  .box (degrees 256 704) (degrees 384 768) (squareData yS60 yS91 yS61 yS92) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS69 : Subdivision specS :=
  .box (degrees 384 640) (degrees 512 768) (squareData yS90 yS100 yS92 yS101) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS70 : Subdivision specS :=
  .box (degrees 256 768) (degrees 384 896) (squareData yS61 yS92 yS62 yS93) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS71 : Subdivision specS :=
  .box (degrees 384 768) (degrees 512 896) (squareData yS92 yS101 yS93 yS102) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS72 : Subdivision specS :=
  .box (degrees 256 896) (degrees 512 960) (squareData yS62 yS102 yS63 yS103) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS73 : Subdivision specS :=
  .box (degrees 512 512) (degrees 640 576) (squareData yS98 yS104 yS99 yS105) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS74 : Subdivision specS :=
  .box (degrees 512 576) (degrees 640 640) (squareData yS99 yS105 yS100 yS106) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS75 : Subdivision specS :=
  .box (degrees 512 640) (degrees 640 768) (squareData yS100 yS106 yS101 yS107) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS76 : Subdivision specS :=
  .box (degrees 640 640) (degrees 768 768) (squareData yS106 yS109 yS107 yS110) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bS77 : Subdivision specS :=
  .box (degrees 512 768) (degrees 640 896) (squareData yS101 yS107 yS102 yS108) (by decide +kernel)
def treeS : Subdivision specS :=
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bS0
  (.fork 1 bS1
  bS2))
  (.fork 1 .discard
  (.fork 1 (.fork 0 bS3
  .discard)
  (.fork 0 bS4
  bS5))))
  (.fork 1 (.fork 0 (.fork 1 bS6
  (.fork 0 bS7
  bS8))
  (.fork 1 (.fork 0 bS9
  (.fork 1 bS10
  (.fork 0 bS11
  bS12)))
  (.fork 0 (.fork 1 bS13
  bS14)
  (.fork 1 bS15
  (.fork 0 bS16
  bS17)))))
  (.fork 0 (.fork 1 bS18
  bS19)
  (.fork 1 (.fork 0 bS20
  (.fork 1 (.fork 0 bS21
  bS22)
  bS23))
  (.fork 0 bS24
  (.fork 1 bS25
  bS26))))))
  (.fork 1 .discard
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 bS27
  .discard)
  (.fork 0 bS28
  bS29))
  .discard)
  (.fork 0 (.fork 1 (.fork 0 bS30
  bS31)
  (.fork 0 bS32
  bS33))
  (.fork 1 (.fork 0 bS34
  .discard)
  (.fork 0 bS35
  bS36))))
  .discard)
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 bS37
  bS38)
  bS39)
  (.fork 1 (.fork 0 bS40
  bS41)
  bS42))
  (.fork 0 (.fork 1 bS43
  bS44)
  bS45))
  (.fork 0 (.fork 1 bS46
  bS47)
  (.fork 1 .discard
  bS48))))))
  (.fork 0 (.fork 1 (.fork 1 (.fork 0 (.fork 1 bS49
  bS50)
  (.fork 1 (.fork 0 bS51
  bS52)
  bS53))
  (.fork 0 bS54
  (.fork 1 bS55
  bS56)))
  (.fork 1 (.fork 0 bS57
  bS58)
  (.fork 1 (.fork 0 bS59
  bS60)
  bS61)))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 (.fork 0 bS62
  bS63)
  bS64)
  (.fork 1 bS65
  bS66))
  (.fork 0 (.fork 1 bS67
  bS68)
  bS69))
  (.fork 1 (.fork 0 bS70
  bS71)
  (.fork 1 bS72
  .discard)))))
  (.fork 1 .discard
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 1 bS73
  bS74)
  bS75)
  (.fork 1 .discard
  bS76))
  (.fork 1 (.fork 0 bS77
  .discard)
  .discard))
  (.fork 1 .discard
  .discard))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem closedS : specS.RuledOut domainS :=
  proveDomain soundS treeS (by decide +kernel)

end MaxTerm513
