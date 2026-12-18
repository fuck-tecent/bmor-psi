import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsG1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsG2

noncomputable section
namespace MaxTerm513
open Packed Box

set_option maxHeartbeats 5000000 in
def bG0 : Subdivision specG :=
  .box (degrees 0 0) (degrees 128 128) (squareData yG0 yG19 yG1 yG20) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG1 : Subdivision specG :=
  .box (degrees 0 128) (degrees 128 192) (squareData yG1 yG20 yG2 yG21) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG2 : Subdivision specG :=
  .box (degrees 0 192) (degrees 64 256) (squareData yG2 yG14 yG3 yG15) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG3 : Subdivision specG :=
  .box (degrees 64 192) (degrees 128 256) (squareData yG14 yG21 yG15 yG22) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG4 : Subdivision specG :=
  .box (degrees 128 128) (degrees 192 192) (squareData yG20 yG31 yG21 yG32) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG5 : Subdivision specG :=
  .box (degrees 128 192) (degrees 192 256) (squareData yG21 yG32 yG22 yG33) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG6 : Subdivision specG :=
  .box (degrees 192 192) (degrees 256 256) (squareData yG32 yG38 yG33 yG39) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG7 : Subdivision specG :=
  .box (degrees 0 256) (degrees 64 320) (squareData yG3 yG15 yG4 yG16) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG8 : Subdivision specG :=
  .box (degrees 64 256) (degrees 128 320) (squareData yG15 yG22 yG16 yG23) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG9 : Subdivision specG :=
  .box (degrees 0 320) (degrees 128 384) (squareData yG4 yG23 yG5 yG24) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG10 : Subdivision specG :=
  .box (degrees 128 256) (degrees 192 320) (squareData yG22 yG33 yG23 yG34) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG11 : Subdivision specG :=
  .box (degrees 128 320) (degrees 192 384) (squareData yG23 yG34 yG24 yG35) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG12 : Subdivision specG :=
  .box (degrees 192 256) (degrees 256 320) (squareData yG33 yG39 yG34 yG40) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG13 : Subdivision specG :=
  .box (degrees 192 320) (degrees 256 384) (squareData yG34 yG40 yG35 yG41) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG14 : Subdivision specG :=
  .box (degrees 0 384) (degrees 128 448) (squareData yG5 yG24 yG6 yG25) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG15 : Subdivision specG :=
  .box (degrees 0 448) (degrees 64 512) (squareData yG6 yG17 yG7 yG18) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG16 : Subdivision specG :=
  .box (degrees 64 448) (degrees 128 512) (squareData yG17 yG25 yG18 yG26) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG17 : Subdivision specG :=
  .box (degrees 128 384) (degrees 192 448) (squareData yG24 yG35 yG25 yG36) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG18 : Subdivision specG :=
  .box (degrees 192 384) (degrees 256 448) (squareData yG35 yG41 yG36 yG42) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG19 : Subdivision specG :=
  .box (degrees 128 448) (degrees 192 512) (squareData yG25 yG36 yG26 yG37) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG20 : Subdivision specG :=
  .box (degrees 192 448) (degrees 256 512) (squareData yG36 yG42 yG37 yG43) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG21 : Subdivision specG :=
  .box (degrees 256 256) (degrees 320 320) (squareData yG39 yG50 yG40 yG51) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG22 : Subdivision specG :=
  .box (degrees 256 320) (degrees 320 384) (squareData yG40 yG51 yG41 yG52) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG23 : Subdivision specG :=
  .box (degrees 320 320) (degrees 384 384) (squareData yG51 yG54 yG52 yG55) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG24 : Subdivision specG :=
  .box (degrees 256 384) (degrees 320 448) (squareData yG41 yG52 yG42 yG53) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG25 : Subdivision specG :=
  .box (degrees 320 384) (degrees 384 448) (squareData yG52 yG55 yG53 yG56) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG26 : Subdivision specG :=
  .box (degrees 256 448) (degrees 384 512) (squareData yG42 yG56 yG43 yG57) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG27 : Subdivision specG :=
  .box (degrees 384 384) (degrees 512 512) (squareData yG55 yG62 yG57 yG63) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG28 : Subdivision specG :=
  .box (degrees 0 512) (degrees 128 576) (squareData yG7 yG26 yG8 yG27) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG29 : Subdivision specG :=
  .box (degrees 0 576) (degrees 128 640) (squareData yG8 yG27 yG9 yG28) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG30 : Subdivision specG :=
  .box (degrees 128 512) (degrees 256 576) (squareData yG26 yG43 yG27 yG44) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG31 : Subdivision specG :=
  .box (degrees 128 576) (degrees 256 640) (squareData yG27 yG44 yG28 yG45) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG32 : Subdivision specG :=
  .box (degrees 0 640) (degrees 128 768) (squareData yG9 yG28 yG10 yG29) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG33 : Subdivision specG :=
  .box (degrees 128 640) (degrees 256 768) (squareData yG28 yG45 yG29 yG46) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG34 : Subdivision specG :=
  .box (degrees 0 768) (degrees 128 896) (squareData yG10 yG29 yG11 yG30) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG35 : Subdivision specG :=
  .box (degrees 128 768) (degrees 256 896) (squareData yG29 yG46 yG30 yG47) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG36 : Subdivision specG :=
  .box (degrees 0 896) (degrees 256 960) (squareData yG11 yG47 yG12 yG48) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG37 : Subdivision specG :=
  .box (degrees 0 960) (degrees 256 1024) (squareData yG12 yG48 yG13 yG49) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG38 : Subdivision specG :=
  .box (degrees 256 512) (degrees 384 576) (squareData yG43 yG57 yG44 yG58) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG39 : Subdivision specG :=
  .box (degrees 256 576) (degrees 384 640) (squareData yG44 yG58 yG45 yG59) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG40 : Subdivision specG :=
  .box (degrees 384 512) (degrees 512 640) (squareData yG57 yG63 yG59 yG64) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG41 : Subdivision specG :=
  .box (degrees 256 640) (degrees 384 768) (squareData yG45 yG59 yG46 yG60) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG42 : Subdivision specG :=
  .box (degrees 384 640) (degrees 512 768) (squareData yG59 yG64 yG60 yG65) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG43 : Subdivision specG :=
  .box (degrees 256 768) (degrees 384 896) (squareData yG46 yG60 yG47 yG61) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG44 : Subdivision specG :=
  .box (degrees 384 768) (degrees 512 896) (squareData yG60 yG65 yG61 yG66) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG45 : Subdivision specG :=
  .box (degrees 256 896) (degrees 512 960) (squareData yG47 yG66 yG48 yG67) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG46 : Subdivision specG :=
  .box (degrees 512 512) (degrees 640 640) (squareData yG63 yG68 yG64 yG69) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG47 : Subdivision specG :=
  .box (degrees 512 640) (degrees 640 768) (squareData yG64 yG69 yG65 yG70) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG48 : Subdivision specG :=
  .box (degrees 640 640) (degrees 768 768) (squareData yG69 yG72 yG70 yG73) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bG49 : Subdivision specG :=
  .box (degrees 512 768) (degrees 640 896) (squareData yG65 yG70 yG66 yG71) (by decide +kernel)
def treeG : Subdivision specG :=
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bG0
  (.fork 1 bG1
  (.fork 0 bG2
  bG3)))
  (.fork 1 .discard
  (.fork 1 (.fork 0 bG4
  .discard)
  (.fork 0 bG5
  bG6))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bG7
  bG8)
  bG9)
  (.fork 0 (.fork 1 bG10
  bG11)
  (.fork 1 bG12
  bG13)))
  (.fork 0 (.fork 1 bG14
  (.fork 0 bG15
  bG16))
  (.fork 1 (.fork 0 bG17
  bG18)
  (.fork 0 bG19
  bG20)))))
  (.fork 1 .discard
  (.fork 0 (.fork 1 (.fork 1 (.fork 0 bG21
  .discard)
  (.fork 0 bG22
  bG23))
  (.fork 1 (.fork 0 bG24
  bG25)
  bG26))
  (.fork 1 .discard
  bG27))))
  (.fork 0 (.fork 1 (.fork 1 (.fork 0 (.fork 1 bG28
  bG29)
  (.fork 1 bG30
  bG31))
  (.fork 0 bG32
  bG33))
  (.fork 1 (.fork 0 bG34
  bG35)
  (.fork 1 bG36
  bG37)))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 bG38
  bG39)
  bG40)
  (.fork 0 bG41
  bG42))
  (.fork 1 (.fork 0 bG43
  bG44)
  (.fork 1 bG45
  .discard)))))
  (.fork 1 .discard
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bG46
  bG47)
  (.fork 1 .discard
  bG48))
  (.fork 1 (.fork 0 bG49
  .discard)
  .discard))
  (.fork 1 .discard
  .discard))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem closedG : specG.RuledOut domainS :=
  proveDomain soundG treeG (by decide +kernel)

end MaxTerm513
