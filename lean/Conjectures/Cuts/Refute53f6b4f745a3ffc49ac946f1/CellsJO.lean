import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJO1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJO2

noncomputable section
namespace MaxTerm513
open Packed Box

set_option maxHeartbeats 5000000 in
def bJO0 : Subdivision specJO :=
  .box (degrees 0 0) (degrees 256 256) (squareData yJO0 yJO9 yJO1 yJO10) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO1 : Subdivision specJO :=
  .box (degrees 0 256) (degrees 256 384) (squareData yJO1 yJO10 yJO2 yJO11) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO2 : Subdivision specJO :=
  .box (degrees 0 384) (degrees 256 512) (squareData yJO2 yJO11 yJO3 yJO13) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO3 : Subdivision specJO :=
  .box (degrees 256 0) (degrees 384 256) (squareData yJO9 yJO21 yJO10 yJO22) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO4 : Subdivision specJO :=
  .box (degrees 384 0) (degrees 512 256) (squareData yJO21 yJO35 yJO22 yJO36) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO5 : Subdivision specJO :=
  .box (degrees 256 256) (degrees 384 384) (squareData yJO10 yJO22 yJO11 yJO23) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO6 : Subdivision specJO :=
  .box (degrees 256 384) (degrees 384 448) (squareData yJO11 yJO23 yJO12 yJO24) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO7 : Subdivision specJO :=
  .box (degrees 256 448) (degrees 384 512) (squareData yJO12 yJO24 yJO13 yJO25) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO8 : Subdivision specJO :=
  .box (degrees 384 256) (degrees 448 384) (squareData yJO22 yJO31 yJO23 yJO32) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO9 : Subdivision specJO :=
  .box (degrees 448 256) (degrees 512 384) (squareData yJO31 yJO36 yJO32 yJO37) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO10 : Subdivision specJO :=
  .box (degrees 384 384) (degrees 448 448) (squareData yJO23 yJO32 yJO24 yJO33) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO11 : Subdivision specJO :=
  .box (degrees 384 448) (degrees 448 512) (squareData yJO24 yJO33 yJO25 yJO34) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO12 : Subdivision specJO :=
  .box (degrees 448 384) (degrees 512 448) (squareData yJO32 yJO37 yJO33 yJO38) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO13 : Subdivision specJO :=
  .box (degrees 448 448) (degrees 512 512) (squareData yJO33 yJO38 yJO34 yJO39) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO14 : Subdivision specJO :=
  .box (degrees 0 512) (degrees 256 640) (squareData yJO3 yJO13 yJO4 yJO15) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO15 : Subdivision specJO :=
  .box (degrees 0 640) (degrees 256 768) (squareData yJO4 yJO15 yJO5 yJO17) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO16 : Subdivision specJO :=
  .box (degrees 0 768) (degrees 256 896) (squareData yJO5 yJO17 yJO6 yJO18) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO17 : Subdivision specJO :=
  .box (degrees 0 896) (degrees 256 960) (squareData yJO6 yJO18 yJO7 yJO19) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO18 : Subdivision specJO :=
  .box (degrees 0 960) (degrees 256 1024) (squareData yJO7 yJO19 yJO8 yJO20) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO19 : Subdivision specJO :=
  .box (degrees 256 512) (degrees 384 576) (squareData yJO13 yJO25 yJO14 yJO26) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO20 : Subdivision specJO :=
  .box (degrees 256 576) (degrees 384 640) (squareData yJO14 yJO26 yJO15 yJO27) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO21 : Subdivision specJO :=
  .box (degrees 384 512) (degrees 512 576) (squareData yJO25 yJO39 yJO26 yJO40) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO22 : Subdivision specJO :=
  .box (degrees 384 576) (degrees 512 640) (squareData yJO26 yJO40 yJO27 yJO41) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO23 : Subdivision specJO :=
  .box (degrees 256 640) (degrees 384 704) (squareData yJO15 yJO27 yJO16 yJO28) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO24 : Subdivision specJO :=
  .box (degrees 256 704) (degrees 384 768) (squareData yJO16 yJO28 yJO17 yJO29) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO25 : Subdivision specJO :=
  .box (degrees 384 640) (degrees 512 768) (squareData yJO27 yJO41 yJO29 yJO43) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO26 : Subdivision specJO :=
  .box (degrees 256 768) (degrees 384 896) (squareData yJO17 yJO29 yJO18 yJO30) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO27 : Subdivision specJO :=
  .box (degrees 384 768) (degrees 512 896) (squareData yJO29 yJO43 yJO30 yJO45) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO28 : Subdivision specJO :=
  .box (degrees 256 896) (degrees 512 960) (squareData yJO18 yJO45 yJO19 yJO46) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO29 : Subdivision specJO :=
  .box (degrees 512 0) (degrees 640 256) (squareData yJO35 yJO49 yJO36 yJO50) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO30 : Subdivision specJO :=
  .box (degrees 640 0) (degrees 768 256) (squareData yJO49 yJO64 yJO50 yJO65) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO31 : Subdivision specJO :=
  .box (degrees 512 256) (degrees 640 384) (squareData yJO36 yJO50 yJO37 yJO51) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO32 : Subdivision specJO :=
  .box (degrees 512 384) (degrees 576 512) (squareData yJO37 yJO47 yJO39 yJO48) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO33 : Subdivision specJO :=
  .box (degrees 576 384) (degrees 640 512) (squareData yJO47 yJO51 yJO48 yJO52) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO34 : Subdivision specJO :=
  .box (degrees 640 256) (degrees 704 384) (squareData yJO50 yJO59 yJO51 yJO60) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO35 : Subdivision specJO :=
  .box (degrees 704 256) (degrees 768 384) (squareData yJO59 yJO65 yJO60 yJO66) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO36 : Subdivision specJO :=
  .box (degrees 640 384) (degrees 704 512) (squareData yJO51 yJO60 yJO52 yJO61) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO37 : Subdivision specJO :=
  .box (degrees 704 384) (degrees 768 512) (squareData yJO60 yJO66 yJO61 yJO67) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO38 : Subdivision specJO :=
  .box (degrees 768 0) (degrees 832 256) (squareData yJO64 yJO70 yJO65 yJO71) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO39 : Subdivision specJO :=
  .box (degrees 832 0) (degrees 896 256) (squareData yJO70 yJO74 yJO71 yJO75) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO40 : Subdivision specJO :=
  .box (degrees 896 0) (degrees 960 256) (squareData yJO74 yJO78 yJO75 yJO79) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO41 : Subdivision specJO :=
  .box (degrees 960 0) (degrees 1024 256) (squareData yJO78 yJO81 yJO79 yJO82) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO42 : Subdivision specJO :=
  .box (degrees 768 256) (degrees 832 512) (squareData yJO65 yJO71 yJO67 yJO72) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO43 : Subdivision specJO :=
  .box (degrees 832 256) (degrees 896 512) (squareData yJO71 yJO75 yJO72 yJO76) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO44 : Subdivision specJO :=
  .box (degrees 896 256) (degrees 960 512) (squareData yJO75 yJO79 yJO76 yJO80) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO45 : Subdivision specJO :=
  .box (degrees 512 512) (degrees 640 576) (squareData yJO39 yJO52 yJO40 yJO53) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO46 : Subdivision specJO :=
  .box (degrees 512 576) (degrees 640 640) (squareData yJO40 yJO53 yJO41 yJO54) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO47 : Subdivision specJO :=
  .box (degrees 512 640) (degrees 640 704) (squareData yJO41 yJO54 yJO42 yJO55) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO48 : Subdivision specJO :=
  .box (degrees 512 704) (degrees 640 768) (squareData yJO42 yJO55 yJO43 yJO56) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO49 : Subdivision specJO :=
  .box (degrees 640 512) (degrees 704 640) (squareData yJO52 yJO61 yJO54 yJO62) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO50 : Subdivision specJO :=
  .box (degrees 704 512) (degrees 768 640) (squareData yJO61 yJO67 yJO62 yJO68) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO51 : Subdivision specJO :=
  .box (degrees 640 640) (degrees 704 768) (squareData yJO54 yJO62 yJO56 yJO63) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO52 : Subdivision specJO :=
  .box (degrees 704 640) (degrees 768 768) (squareData yJO62 yJO68 yJO63 yJO69) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO53 : Subdivision specJO :=
  .box (degrees 512 768) (degrees 640 832) (squareData yJO43 yJO56 yJO44 yJO57) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO54 : Subdivision specJO :=
  .box (degrees 512 832) (degrees 640 896) (squareData yJO44 yJO57 yJO45 yJO58) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO55 : Subdivision specJO :=
  .box (degrees 768 512) (degrees 832 640) (squareData yJO67 yJO72 yJO68 yJO73) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJO56 : Subdivision specJO :=
  .box (degrees 832 512) (degrees 896 640) (squareData yJO72 yJO76 yJO73 yJO77) (by decide +kernel)
def treeJO : Subdivision specJO :=
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bJO0
  (.fork 1 bJO1
  bJO2))
  (.fork 1 (.fork 0 bJO3
  bJO4)
  (.fork 0 (.fork 1 bJO5
  (.fork 1 bJO6
  bJO7))
  (.fork 1 (.fork 0 bJO8
  bJO9)
  (.fork 0 (.fork 1 bJO10
  bJO11)
  (.fork 1 bJO12
  bJO13))))))
  (.fork 0 (.fork 1 (.fork 1 bJO14
  bJO15)
  (.fork 1 bJO16
  (.fork 1 bJO17
  bJO18)))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 bJO19
  bJO20)
  (.fork 1 bJO21
  bJO22))
  (.fork 0 (.fork 1 bJO23
  bJO24)
  bJO25))
  (.fork 1 (.fork 0 bJO26
  bJO27)
  (.fork 1 bJO28
  .discard)))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bJO29
  bJO30)
  (.fork 0 (.fork 1 bJO31
  (.fork 0 bJO32
  bJO33))
  (.fork 1 (.fork 0 bJO34
  bJO35)
  (.fork 0 bJO36
  bJO37))))
  (.fork 1 (.fork 0 (.fork 0 bJO38
  bJO39)
  (.fork 0 bJO40
  bJO41))
  (.fork 0 (.fork 0 bJO42
  bJO43)
  (.fork 0 bJO44
  .discard))))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 1 bJO45
  bJO46)
  (.fork 1 bJO47
  bJO48))
  (.fork 1 (.fork 0 bJO49
  bJO50)
  (.fork 0 bJO51
  bJO52)))
  (.fork 1 (.fork 0 (.fork 1 bJO53
  bJO54)
  .discard)
  .discard))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bJO55
  bJO56)
  .discard)
  .discard)
  .discard))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem closedJO : specJO.RuledOut domainD :=
  proveDomain soundJO treeJO (by decide +kernel)

end MaxTerm513
