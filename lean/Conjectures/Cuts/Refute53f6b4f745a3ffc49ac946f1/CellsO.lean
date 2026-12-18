import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsO1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsO2
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsO3
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsO4
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsO5
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsO6

noncomputable section
namespace MaxTerm513
open Packed Box

set_option maxHeartbeats 5000000 in
def bO0 : Subdivision specO :=
  .box (degrees 0 0) (degrees 256 256) (squareData yO0 yO62 yO1 yO63) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO1 : Subdivision specO :=
  .box (degrees 0 256) (degrees 256 384) (squareData yO1 yO63 yO2 yO64) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO2 : Subdivision specO :=
  .box (degrees 0 384) (degrees 256 448) (squareData yO2 yO64 yO3 yO65) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO3 : Subdivision specO :=
  .box (degrees 0 448) (degrees 128 512) (squareData yO3 yO30 yO4 yO31) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO4 : Subdivision specO :=
  .box (degrees 128 448) (degrees 256 512) (squareData yO30 yO65 yO31 yO66) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO5 : Subdivision specO :=
  .box (degrees 256 0) (degrees 384 256) (squareData yO62 yO97 yO63 yO98) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO6 : Subdivision specO :=
  .box (degrees 384 0) (degrees 448 256) (squareData yO97 yO116 yO98 yO117) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO7 : Subdivision specO :=
  .box (degrees 448 0) (degrees 512 256) (squareData yO116 yO126 yO117 yO127) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO8 : Subdivision specO :=
  .box (degrees 256 256) (degrees 384 384) (squareData yO63 yO98 yO64 yO99) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO9 : Subdivision specO :=
  .box (degrees 256 384) (degrees 320 448) (squareData yO64 yO85 yO65 yO86) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO10 : Subdivision specO :=
  .box (degrees 320 384) (degrees 384 448) (squareData yO85 yO99 yO86 yO100) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO11 : Subdivision specO :=
  .box (degrees 256 448) (degrees 320 512) (squareData yO65 yO86 yO66 yO88) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO12 : Subdivision specO :=
  .box (degrees 320 448) (degrees 384 480) (squareData yO86 yO100 yO87 yO101) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO13 : Subdivision specO :=
  .box (degrees 320 480) (degrees 384 512) (squareData yO87 yO101 yO88 yO102) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO14 : Subdivision specO :=
  .box (degrees 384 256) (degrees 448 384) (squareData yO98 yO117 yO99 yO118) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO15 : Subdivision specO :=
  .box (degrees 448 256) (degrees 512 384) (squareData yO117 yO127 yO118 yO128) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO16 : Subdivision specO :=
  .box (degrees 384 384) (degrees 448 448) (squareData yO99 yO118 yO100 yO119) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO17 : Subdivision specO :=
  .box (degrees 448 384) (degrees 512 448) (squareData yO118 yO128 yO119 yO129) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO18 : Subdivision specO :=
  .box (degrees 384 448) (degrees 448 512) (squareData yO100 yO119 yO102 yO120) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO19 : Subdivision specO :=
  .box (degrees 448 448) (degrees 512 512) (squareData yO119 yO129 yO120 yO130) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO20 : Subdivision specO :=
  .box (degrees 0 512) (degrees 128 544) (squareData yO4 yO31 yO5 yO32) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO21 : Subdivision specO :=
  .box (degrees 0 544) (degrees 128 576) (squareData yO5 yO32 yO6 yO33) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO22 : Subdivision specO :=
  .box (degrees 128 512) (degrees 192 544) (squareData yO31 yO48 yO32 yO49) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO23 : Subdivision specO :=
  .box (degrees 192 512) (degrees 256 544) (squareData yO48 yO66 yO49 yO67) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO24 : Subdivision specO :=
  .box (degrees 128 544) (degrees 192 576) (squareData yO32 yO49 yO33 yO50) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO25 : Subdivision specO :=
  .box (degrees 192 544) (degrees 256 576) (squareData yO49 yO67 yO50 yO68) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO26 : Subdivision specO :=
  .box (degrees 0 576) (degrees 128 592) (squareData yO6 yO33 yO7 yO34) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO27 : Subdivision specO :=
  .box (degrees 0 592) (degrees 64 608) (squareData yO7 yO25 yO8 yO26) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO28 : Subdivision specO :=
  .box (degrees 64 592) (degrees 128 608) (squareData yO25 yO34 yO26 yO35) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO29 : Subdivision specO :=
  .box (degrees 0 608) (degrees 64 624) (squareData yO8 yO26 yO9 yO27) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO30 : Subdivision specO :=
  .box (degrees 64 608) (degrees 128 624) (squareData yO26 yO35 yO27 yO36) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO31 : Subdivision specO :=
  .box (degrees 0 624) (degrees 128 640) (squareData yO9 yO36 yO10 yO37) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO32 : Subdivision specO :=
  .box (degrees 128 576) (degrees 192 608) (squareData yO33 yO50 yO35 yO52) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO33 : Subdivision specO :=
  .box (degrees 192 576) (degrees 256 592) (squareData yO50 yO68 yO51 yO69) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO34 : Subdivision specO :=
  .box (degrees 192 592) (degrees 256 608) (squareData yO51 yO69 yO52 yO70) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO35 : Subdivision specO :=
  .box (degrees 128 608) (degrees 192 624) (squareData yO35 yO52 yO36 yO53) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO36 : Subdivision specO :=
  .box (degrees 128 624) (degrees 192 640) (squareData yO36 yO53 yO37 yO54) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO37 : Subdivision specO :=
  .box (degrees 192 608) (degrees 256 640) (squareData yO52 yO70 yO54 yO71) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO38 : Subdivision specO :=
  .box (degrees 0 640) (degrees 128 672) (squareData yO10 yO37 yO11 yO38) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO39 : Subdivision specO :=
  .box (degrees 0 672) (degrees 64 704) (squareData yO11 yO28 yO12 yO29) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO40 : Subdivision specO :=
  .box (degrees 64 672) (degrees 128 704) (squareData yO28 yO38 yO29 yO39) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO41 : Subdivision specO :=
  .box (degrees 128 640) (degrees 192 672) (squareData yO37 yO54 yO38 yO55) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO42 : Subdivision specO :=
  .box (degrees 192 640) (degrees 256 672) (squareData yO54 yO71 yO55 yO72) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO43 : Subdivision specO :=
  .box (degrees 128 672) (degrees 192 704) (squareData yO38 yO55 yO39 yO56) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO44 : Subdivision specO :=
  .box (degrees 192 672) (degrees 256 704) (squareData yO55 yO72 yO56 yO73) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO45 : Subdivision specO :=
  .box (degrees 0 704) (degrees 128 720) (squareData yO12 yO39 yO13 yO40) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO46 : Subdivision specO :=
  .box (degrees 0 720) (degrees 128 736) (squareData yO13 yO40 yO14 yO41) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO47 : Subdivision specO :=
  .box (degrees 0 736) (degrees 128 752) (squareData yO14 yO41 yO15 yO42) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO48 : Subdivision specO :=
  .box (degrees 0 752) (degrees 128 768) (squareData yO15 yO42 yO16 yO43) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO49 : Subdivision specO :=
  .box (degrees 128 704) (degrees 192 720) (squareData yO39 yO56 yO40 yO57) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO50 : Subdivision specO :=
  .box (degrees 128 720) (degrees 192 736) (squareData yO40 yO57 yO41 yO58) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO51 : Subdivision specO :=
  .box (degrees 192 704) (degrees 256 720) (squareData yO56 yO73 yO57 yO74) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO52 : Subdivision specO :=
  .box (degrees 192 720) (degrees 256 736) (squareData yO57 yO74 yO58 yO75) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO53 : Subdivision specO :=
  .box (degrees 128 736) (degrees 192 768) (squareData yO41 yO58 yO43 yO59) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO54 : Subdivision specO :=
  .box (degrees 192 736) (degrees 256 768) (squareData yO58 yO75 yO59 yO76) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO55 : Subdivision specO :=
  .box (degrees 0 768) (degrees 128 800) (squareData yO16 yO43 yO17 yO44) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO56 : Subdivision specO :=
  .box (degrees 0 800) (degrees 128 832) (squareData yO17 yO44 yO18 yO45) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO57 : Subdivision specO :=
  .box (degrees 128 768) (degrees 256 800) (squareData yO43 yO76 yO44 yO77) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO58 : Subdivision specO :=
  .box (degrees 128 800) (degrees 192 832) (squareData yO44 yO60 yO45 yO61) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO59 : Subdivision specO :=
  .box (degrees 192 800) (degrees 256 832) (squareData yO60 yO77 yO61 yO78) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO60 : Subdivision specO :=
  .box (degrees 0 832) (degrees 128 864) (squareData yO18 yO45 yO19 yO46) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO61 : Subdivision specO :=
  .box (degrees 128 832) (degrees 256 864) (squareData yO45 yO78 yO46 yO79) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO62 : Subdivision specO :=
  .box (degrees 0 864) (degrees 128 896) (squareData yO19 yO46 yO20 yO47) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO63 : Subdivision specO :=
  .box (degrees 128 864) (degrees 256 896) (squareData yO46 yO79 yO47 yO80) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO64 : Subdivision specO :=
  .box (degrees 0 896) (degrees 256 928) (squareData yO20 yO80 yO21 yO81) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO65 : Subdivision specO :=
  .box (degrees 0 928) (degrees 256 960) (squareData yO21 yO81 yO22 yO82) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO66 : Subdivision specO :=
  .box (degrees 0 960) (degrees 256 992) (squareData yO22 yO82 yO23 yO83) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO67 : Subdivision specO :=
  .box (degrees 0 992) (degrees 256 1024) (squareData yO23 yO83 yO24 yO84) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO68 : Subdivision specO :=
  .box (degrees 256 512) (degrees 320 544) (squareData yO66 yO88 yO67 yO89) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO69 : Subdivision specO :=
  .box (degrees 256 544) (degrees 320 576) (squareData yO67 yO89 yO68 yO90) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO70 : Subdivision specO :=
  .box (degrees 320 512) (degrees 384 544) (squareData yO88 yO102 yO89 yO103) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO71 : Subdivision specO :=
  .box (degrees 320 544) (degrees 384 576) (squareData yO89 yO103 yO90 yO104) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO72 : Subdivision specO :=
  .box (degrees 256 576) (degrees 320 608) (squareData yO68 yO90 yO70 yO91) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO73 : Subdivision specO :=
  .box (degrees 320 576) (degrees 384 608) (squareData yO90 yO104 yO91 yO105) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO74 : Subdivision specO :=
  .box (degrees 256 608) (degrees 320 640) (squareData yO70 yO91 yO71 yO92) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO75 : Subdivision specO :=
  .box (degrees 320 608) (degrees 384 640) (squareData yO91 yO105 yO92 yO106) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO76 : Subdivision specO :=
  .box (degrees 384 512) (degrees 448 544) (squareData yO102 yO120 yO103 yO121) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO77 : Subdivision specO :=
  .box (degrees 384 544) (degrees 448 576) (squareData yO103 yO121 yO104 yO122) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO78 : Subdivision specO :=
  .box (degrees 448 512) (degrees 512 576) (squareData yO120 yO130 yO122 yO131) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO79 : Subdivision specO :=
  .box (degrees 384 576) (degrees 448 640) (squareData yO104 yO122 yO106 yO123) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO80 : Subdivision specO :=
  .box (degrees 448 576) (degrees 512 640) (squareData yO122 yO131 yO123 yO132) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO81 : Subdivision specO :=
  .box (degrees 256 640) (degrees 320 672) (squareData yO71 yO92 yO72 yO93) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO82 : Subdivision specO :=
  .box (degrees 320 640) (degrees 384 672) (squareData yO92 yO106 yO93 yO107) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO83 : Subdivision specO :=
  .box (degrees 256 672) (degrees 320 704) (squareData yO72 yO93 yO73 yO94) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO84 : Subdivision specO :=
  .box (degrees 320 672) (degrees 384 704) (squareData yO93 yO107 yO94 yO108) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO85 : Subdivision specO :=
  .box (degrees 384 640) (degrees 448 672) (squareData yO106 yO123 yO107 yO124) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO86 : Subdivision specO :=
  .box (degrees 448 640) (degrees 512 672) (squareData yO123 yO132 yO124 yO133) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO87 : Subdivision specO :=
  .box (degrees 384 672) (degrees 448 704) (squareData yO107 yO124 yO108 yO125) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO88 : Subdivision specO :=
  .box (degrees 448 672) (degrees 512 704) (squareData yO124 yO133 yO125 yO134) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO89 : Subdivision specO :=
  .box (degrees 256 704) (degrees 320 736) (squareData yO73 yO94 yO75 yO95) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO90 : Subdivision specO :=
  .box (degrees 320 704) (degrees 384 736) (squareData yO94 yO108 yO95 yO109) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO91 : Subdivision specO :=
  .box (degrees 256 736) (degrees 320 768) (squareData yO75 yO95 yO76 yO96) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO92 : Subdivision specO :=
  .box (degrees 320 736) (degrees 384 768) (squareData yO95 yO109 yO96 yO110) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO93 : Subdivision specO :=
  .box (degrees 384 704) (degrees 512 736) (squareData yO108 yO134 yO109 yO135) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO94 : Subdivision specO :=
  .box (degrees 384 736) (degrees 512 768) (squareData yO109 yO135 yO110 yO136) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO95 : Subdivision specO :=
  .box (degrees 256 768) (degrees 384 800) (squareData yO76 yO110 yO77 yO111) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO96 : Subdivision specO :=
  .box (degrees 256 800) (degrees 384 832) (squareData yO77 yO111 yO78 yO112) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO97 : Subdivision specO :=
  .box (degrees 384 768) (degrees 512 800) (squareData yO110 yO136 yO111 yO137) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO98 : Subdivision specO :=
  .box (degrees 384 800) (degrees 512 832) (squareData yO111 yO137 yO112 yO138) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO99 : Subdivision specO :=
  .box (degrees 256 832) (degrees 384 864) (squareData yO78 yO112 yO79 yO113) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO100 : Subdivision specO :=
  .box (degrees 256 864) (degrees 384 896) (squareData yO79 yO113 yO80 yO114) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO101 : Subdivision specO :=
  .box (degrees 384 832) (degrees 512 896) (squareData yO112 yO138 yO114 yO139) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO102 : Subdivision specO :=
  .box (degrees 256 896) (degrees 384 960) (squareData yO80 yO114 yO82 yO115) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO103 : Subdivision specO :=
  .box (degrees 384 896) (degrees 512 960) (squareData yO114 yO139 yO115 yO140) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO104 : Subdivision specO :=
  .box (degrees 256 960) (degrees 512 992) (squareData yO82 yO140 yO83 yO141) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO105 : Subdivision specO :=
  .box (degrees 512 0) (degrees 640 256) (squareData yO126 yO150 yO127 yO151) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO106 : Subdivision specO :=
  .box (degrees 640 0) (degrees 704 256) (squareData yO150 yO162 yO151 yO163) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO107 : Subdivision specO :=
  .box (degrees 704 0) (degrees 768 256) (squareData yO162 yO171 yO163 yO172) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO108 : Subdivision specO :=
  .box (degrees 512 256) (degrees 576 384) (squareData yO127 yO142 yO128 yO143) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO109 : Subdivision specO :=
  .box (degrees 576 256) (degrees 640 384) (squareData yO142 yO151 yO143 yO152) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO110 : Subdivision specO :=
  .box (degrees 512 384) (degrees 576 448) (squareData yO128 yO143 yO129 yO144) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO111 : Subdivision specO :=
  .box (degrees 512 448) (degrees 576 512) (squareData yO129 yO144 yO130 yO145) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO112 : Subdivision specO :=
  .box (degrees 576 384) (degrees 640 448) (squareData yO143 yO152 yO144 yO153) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO113 : Subdivision specO :=
  .box (degrees 576 448) (degrees 640 512) (squareData yO144 yO153 yO145 yO154) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO114 : Subdivision specO :=
  .box (degrees 640 256) (degrees 704 384) (squareData yO151 yO163 yO152 yO164) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO115 : Subdivision specO :=
  .box (degrees 640 384) (degrees 704 448) (squareData yO152 yO164 yO153 yO165) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO116 : Subdivision specO :=
  .box (degrees 640 448) (degrees 704 512) (squareData yO153 yO165 yO154 yO166) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO117 : Subdivision specO :=
  .box (degrees 704 256) (degrees 768 384) (squareData yO163 yO172 yO164 yO173) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO118 : Subdivision specO :=
  .box (degrees 704 384) (degrees 768 512) (squareData yO164 yO173 yO166 yO174) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO119 : Subdivision specO :=
  .box (degrees 768 0) (degrees 832 256) (squareData yO171 yO181 yO172 yO182) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO120 : Subdivision specO :=
  .box (degrees 832 0) (degrees 896 256) (squareData yO181 yO188 yO182 yO189) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO121 : Subdivision specO :=
  .box (degrees 896 0) (degrees 960 256) (squareData yO188 yO194 yO189 yO195) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO122 : Subdivision specO :=
  .box (degrees 960 0) (degrees 1024 256) (squareData yO194 yO202 yO195 yO203) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO123 : Subdivision specO :=
  .box (degrees 768 256) (degrees 832 384) (squareData yO172 yO182 yO173 yO183) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO124 : Subdivision specO :=
  .box (degrees 768 384) (degrees 832 512) (squareData yO173 yO183 yO174 yO184) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO125 : Subdivision specO :=
  .box (degrees 832 256) (degrees 896 384) (squareData yO182 yO189 yO183 yO190) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO126 : Subdivision specO :=
  .box (degrees 832 384) (degrees 896 512) (squareData yO183 yO190 yO184 yO191) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO127 : Subdivision specO :=
  .box (degrees 896 256) (degrees 960 384) (squareData yO189 yO195 yO190 yO196) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO128 : Subdivision specO :=
  .box (degrees 896 384) (degrees 960 512) (squareData yO190 yO196 yO191 yO197) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO129 : Subdivision specO :=
  .box (degrees 960 256) (degrees 992 512) (squareData yO195 yO200 yO197 yO201) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO130 : Subdivision specO :=
  .box (degrees 512 512) (degrees 576 576) (squareData yO130 yO145 yO131 yO146) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO131 : Subdivision specO :=
  .box (degrees 512 576) (degrees 576 640) (squareData yO131 yO146 yO132 yO147) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO132 : Subdivision specO :=
  .box (degrees 576 512) (degrees 640 576) (squareData yO145 yO154 yO146 yO155) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO133 : Subdivision specO :=
  .box (degrees 576 576) (degrees 640 640) (squareData yO146 yO155 yO147 yO156) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO134 : Subdivision specO :=
  .box (degrees 512 640) (degrees 576 704) (squareData yO132 yO147 yO134 yO148) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO135 : Subdivision specO :=
  .box (degrees 576 640) (degrees 640 704) (squareData yO147 yO156 yO148 yO157) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO136 : Subdivision specO :=
  .box (degrees 512 704) (degrees 576 768) (squareData yO134 yO148 yO136 yO149) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO137 : Subdivision specO :=
  .box (degrees 576 704) (degrees 640 768) (squareData yO148 yO157 yO149 yO158) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO138 : Subdivision specO :=
  .box (degrees 640 512) (degrees 704 576) (squareData yO154 yO166 yO155 yO167) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO139 : Subdivision specO :=
  .box (degrees 640 576) (degrees 704 640) (squareData yO155 yO167 yO156 yO168) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO140 : Subdivision specO :=
  .box (degrees 704 512) (degrees 768 576) (squareData yO166 yO174 yO167 yO175) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO141 : Subdivision specO :=
  .box (degrees 704 576) (degrees 768 640) (squareData yO167 yO175 yO168 yO176) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO142 : Subdivision specO :=
  .box (degrees 640 640) (degrees 704 704) (squareData yO156 yO168 yO157 yO169) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO143 : Subdivision specO :=
  .box (degrees 640 704) (degrees 704 768) (squareData yO157 yO169 yO158 yO170) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO144 : Subdivision specO :=
  .box (degrees 704 640) (degrees 768 704) (squareData yO168 yO176 yO169 yO177) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO145 : Subdivision specO :=
  .box (degrees 704 704) (degrees 768 768) (squareData yO169 yO177 yO170 yO178) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO146 : Subdivision specO :=
  .box (degrees 512 768) (degrees 640 832) (squareData yO136 yO158 yO138 yO159) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO147 : Subdivision specO :=
  .box (degrees 512 832) (degrees 640 896) (squareData yO138 yO159 yO139 yO160) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO148 : Subdivision specO :=
  .box (degrees 640 768) (degrees 768 832) (squareData yO158 yO178 yO159 yO179) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO149 : Subdivision specO :=
  .box (degrees 640 832) (degrees 768 896) (squareData yO159 yO179 yO160 yO180) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO150 : Subdivision specO :=
  .box (degrees 512 896) (degrees 640 960) (squareData yO139 yO160 yO140 yO161) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO151 : Subdivision specO :=
  .box (degrees 768 512) (degrees 832 640) (squareData yO174 yO184 yO176 yO185) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO152 : Subdivision specO :=
  .box (degrees 832 512) (degrees 896 640) (squareData yO184 yO191 yO185 yO192) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO153 : Subdivision specO :=
  .box (degrees 768 640) (degrees 832 768) (squareData yO176 yO185 yO178 yO186) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO154 : Subdivision specO :=
  .box (degrees 832 640) (degrees 896 768) (squareData yO185 yO192 yO186 yO193) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO155 : Subdivision specO :=
  .box (degrees 896 512) (degrees 960 640) (squareData yO191 yO197 yO192 yO198) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO156 : Subdivision specO :=
  .box (degrees 896 640) (degrees 960 768) (squareData yO192 yO198 yO193 yO199) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bO157 : Subdivision specO :=
  .box (degrees 768 768) (degrees 832 832) (squareData yO178 yO186 yO179 yO187) (by decide +kernel)
def treeO : Subdivision specO :=
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bO0
  (.fork 1 bO1
  (.fork 1 bO2
  (.fork 0 bO3
  bO4))))
  (.fork 1 (.fork 0 bO5
  (.fork 0 bO6
  bO7))
  (.fork 0 (.fork 1 bO8
  (.fork 1 (.fork 0 bO9
  bO10)
  (.fork 0 bO11
  (.fork 1 bO12
  bO13))))
  (.fork 1 (.fork 0 bO14
  bO15)
  (.fork 1 (.fork 0 bO16
  bO17)
  (.fork 0 bO18
  bO19))))))
  (.fork 0 (.fork 1 (.fork 1 (.fork 1 (.fork 0 (.fork 1 bO20
  bO21)
  (.fork 1 (.fork 0 bO22
  bO23)
  (.fork 0 bO24
  bO25)))
  (.fork 0 (.fork 1 (.fork 1 bO26
  (.fork 0 bO27
  bO28))
  (.fork 1 (.fork 0 bO29
  bO30)
  bO31))
  (.fork 1 (.fork 0 bO32
  (.fork 1 bO33
  bO34))
  (.fork 0 (.fork 1 bO35
  bO36)
  bO37))))
  (.fork 1 (.fork 0 (.fork 1 bO38
  (.fork 0 bO39
  bO40))
  (.fork 1 (.fork 0 bO41
  bO42)
  (.fork 0 bO43
  bO44)))
  (.fork 0 (.fork 1 (.fork 1 bO45
  bO46)
  (.fork 1 bO47
  bO48))
  (.fork 1 (.fork 0 (.fork 1 bO49
  bO50)
  (.fork 1 bO51
  bO52))
  (.fork 0 bO53
  bO54)))))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 bO55
  bO56)
  (.fork 1 bO57
  (.fork 0 bO58
  bO59)))
  (.fork 1 (.fork 0 bO60
  bO61)
  (.fork 0 bO62
  bO63)))
  (.fork 1 (.fork 1 bO64
  bO65)
  (.fork 1 bO66
  bO67))))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bO68
  bO69)
  (.fork 1 bO70
  bO71))
  (.fork 1 (.fork 0 bO72
  bO73)
  (.fork 0 bO74
  bO75)))
  (.fork 1 (.fork 0 (.fork 1 bO76
  bO77)
  bO78)
  (.fork 0 bO79
  bO80)))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bO81
  bO82)
  (.fork 0 bO83
  bO84))
  (.fork 1 (.fork 0 bO85
  bO86)
  (.fork 0 bO87
  bO88)))
  (.fork 0 (.fork 1 (.fork 0 bO89
  bO90)
  (.fork 0 bO91
  bO92))
  (.fork 1 bO93
  bO94))))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 bO95
  bO96)
  (.fork 1 bO97
  bO98))
  (.fork 0 (.fork 1 bO99
  bO100)
  bO101))
  (.fork 1 (.fork 0 bO102
  bO103)
  (.fork 1 bO104
  .discard))))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bO105
  (.fork 0 bO106
  bO107))
  (.fork 0 (.fork 1 (.fork 0 bO108
  bO109)
  (.fork 0 (.fork 1 bO110
  bO111)
  (.fork 1 bO112
  bO113)))
  (.fork 0 (.fork 1 bO114
  (.fork 1 bO115
  bO116))
  (.fork 1 bO117
  bO118))))
  (.fork 1 (.fork 0 (.fork 0 bO119
  bO120)
  (.fork 0 bO121
  bO122))
  (.fork 0 (.fork 0 (.fork 1 bO123
  bO124)
  (.fork 1 bO125
  bO126))
  (.fork 0 (.fork 1 bO127
  bO128)
  (.fork 0 bO129
  .discard)))))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bO130
  bO131)
  (.fork 1 bO132
  bO133))
  (.fork 1 (.fork 0 bO134
  bO135)
  (.fork 0 bO136
  bO137)))
  (.fork 1 (.fork 0 (.fork 1 bO138
  bO139)
  (.fork 1 bO140
  bO141))
  (.fork 0 (.fork 1 bO142
  bO143)
  (.fork 1 bO144
  bO145))))
  (.fork 1 (.fork 0 (.fork 1 bO146
  bO147)
  (.fork 1 bO148
  bO149))
  (.fork 1 (.fork 0 bO150
  .discard)
  .discard)))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bO151
  bO152)
  (.fork 0 bO153
  bO154))
  (.fork 0 (.fork 1 bO155
  bO156)
  .discard))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bO157
  .discard)
  .discard)
  .discard)
  .discard)))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem closedO : specO.RuledOut domainO :=
  proveDomain soundO treeO (by decide +kernel)

end MaxTerm513
