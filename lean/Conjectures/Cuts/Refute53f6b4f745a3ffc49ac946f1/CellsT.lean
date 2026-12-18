import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT2
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT3
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT4
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT5
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT6
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT7
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsT8

noncomputable section
namespace MaxTerm513
open Packed Box

set_option maxHeartbeats 5000000 in
def bT0 : Subdivision specT :=
  .box (degrees 0 0) (degrees 256 256) (squareData yT0 yT37 yT1 yT38) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT1 : Subdivision specT :=
  .box (degrees 0 256) (degrees 256 512) (squareData yT1 yT38 yT2 yT39) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT2 : Subdivision specT :=
  .box (degrees 256 0) (degrees 512 256) (squareData yT37 yT129 yT38 yT130) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT3 : Subdivision specT :=
  .box (degrees 256 256) (degrees 384 512) (squareData yT38 yT75 yT39 yT77) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT4 : Subdivision specT :=
  .box (degrees 384 256) (degrees 512 384) (squareData yT75 yT130 yT76 yT131) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT5 : Subdivision specT :=
  .box (degrees 384 384) (degrees 512 512) (squareData yT76 yT131 yT77 yT132) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT6 : Subdivision specT :=
  .box (degrees 0 512) (degrees 256 576) (squareData yT2 yT39 yT3 yT40) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT7 : Subdivision specT :=
  .box (degrees 0 576) (degrees 256 640) (squareData yT3 yT40 yT4 yT41) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT8 : Subdivision specT :=
  .box (degrees 0 640) (degrees 256 672) (squareData yT4 yT41 yT5 yT42) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT9 : Subdivision specT :=
  .box (degrees 0 672) (degrees 128 704) (squareData yT5 yT25 yT6 yT26) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT10 : Subdivision specT :=
  .box (degrees 128 672) (degrees 256 704) (squareData yT25 yT42 yT26 yT44) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT11 : Subdivision specT :=
  .box (degrees 0 704) (degrees 128 720) (squareData yT6 yT26 yT7 yT27) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT12 : Subdivision specT :=
  .box (degrees 0 720) (degrees 128 736) (squareData yT7 yT27 yT8 yT28) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT13 : Subdivision specT :=
  .box (degrees 128 704) (degrees 256 736) (squareData yT26 yT44 yT28 yT46) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT14 : Subdivision specT :=
  .box (degrees 0 736) (degrees 128 768) (squareData yT8 yT28 yT9 yT30) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT15 : Subdivision specT :=
  .box (degrees 128 736) (degrees 256 752) (squareData yT28 yT46 yT29 yT47) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT16 : Subdivision specT :=
  .box (degrees 128 752) (degrees 256 768) (squareData yT29 yT47 yT30 yT48) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT17 : Subdivision specT :=
  .box (degrees 0 768) (degrees 128 784) (squareData yT9 yT30 yT10 yT31) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT18 : Subdivision specT :=
  .box (degrees 0 784) (degrees 128 792) (squareData yT10 yT31 yT11 yT32) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT19 : Subdivision specT :=
  .box (degrees 0 792) (degrees 128 800) (squareData yT11 yT32 yT12 yT33) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT20 : Subdivision specT :=
  .box (degrees 128 768) (degrees 256 784) (squareData yT30 yT48 yT31 yT49) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT21 : Subdivision specT :=
  .box (degrees 128 784) (degrees 256 800) (squareData yT31 yT49 yT33 yT50) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT22 : Subdivision specT :=
  .box (degrees 0 800) (degrees 128 808) (squareData yT12 yT33 yT13 yT34) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT23 : Subdivision specT :=
  .box (degrees 0 808) (degrees 128 816) (squareData yT13 yT34 yT14 yT35) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT24 : Subdivision specT :=
  .box (degrees 128 800) (degrees 256 816) (squareData yT33 yT50 yT35 yT51) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT25 : Subdivision specT :=
  .box (degrees 0 816) (degrees 128 832) (squareData yT14 yT35 yT15 yT36) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT26 : Subdivision specT :=
  .box (degrees 128 816) (degrees 256 832) (squareData yT35 yT51 yT36 yT52) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT27 : Subdivision specT :=
  .box (degrees 0 832) (degrees 256 848) (squareData yT15 yT52 yT16 yT53) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT28 : Subdivision specT :=
  .box (degrees 0 848) (degrees 256 864) (squareData yT16 yT53 yT17 yT54) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT29 : Subdivision specT :=
  .box (degrees 0 864) (degrees 256 880) (squareData yT17 yT54 yT18 yT55) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT30 : Subdivision specT :=
  .box (degrees 0 880) (degrees 256 896) (squareData yT18 yT55 yT19 yT56) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT31 : Subdivision specT :=
  .box (degrees 0 896) (degrees 256 928) (squareData yT19 yT56 yT20 yT57) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT32 : Subdivision specT :=
  .box (degrees 0 928) (degrees 256 960) (squareData yT20 yT57 yT21 yT59) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT33 : Subdivision specT :=
  .box (degrees 0 960) (degrees 256 992) (squareData yT21 yT59 yT22 yT60) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT34 : Subdivision specT :=
  .box (degrees 0 992) (degrees 256 1008) (squareData yT22 yT60 yT23 yT61) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT35 : Subdivision specT :=
  .box (degrees 0 1008) (degrees 256 1024) (squareData yT23 yT61 yT24 yT62) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT36 : Subdivision specT :=
  .box (degrees 256 512) (degrees 384 576) (squareData yT39 yT77 yT40 yT78) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT37 : Subdivision specT :=
  .box (degrees 256 576) (degrees 384 640) (squareData yT40 yT78 yT41 yT79) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT38 : Subdivision specT :=
  .box (degrees 384 512) (degrees 512 576) (squareData yT77 yT132 yT78 yT133) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT39 : Subdivision specT :=
  .box (degrees 384 576) (degrees 448 640) (squareData yT78 yT105 yT79 yT107) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT40 : Subdivision specT :=
  .box (degrees 448 576) (degrees 512 608) (squareData yT105 yT133 yT106 yT134) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT41 : Subdivision specT :=
  .box (degrees 448 608) (degrees 512 640) (squareData yT106 yT134 yT107 yT135) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT42 : Subdivision specT :=
  .box (degrees 256 640) (degrees 320 672) (squareData yT41 yT63 yT42 yT64) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT43 : Subdivision specT :=
  .box (degrees 320 640) (degrees 384 672) (squareData yT63 yT79 yT64 yT80) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT44 : Subdivision specT :=
  .box (degrees 256 672) (degrees 320 688) (squareData yT42 yT64 yT43 yT65) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT45 : Subdivision specT :=
  .box (degrees 320 672) (degrees 384 688) (squareData yT64 yT80 yT65 yT81) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT46 : Subdivision specT :=
  .box (degrees 256 688) (degrees 320 704) (squareData yT43 yT65 yT44 yT66) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT47 : Subdivision specT :=
  .box (degrees 320 688) (degrees 384 704) (squareData yT65 yT81 yT66 yT82) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT48 : Subdivision specT :=
  .box (degrees 384 640) (degrees 448 672) (squareData yT79 yT107 yT80 yT109) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT49 : Subdivision specT :=
  .box (degrees 448 640) (degrees 512 656) (squareData yT107 yT135 yT108 yT136) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT50 : Subdivision specT :=
  .box (degrees 448 656) (degrees 512 672) (squareData yT108 yT136 yT109 yT137) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT51 : Subdivision specT :=
  .box (degrees 384 672) (degrees 448 704) (squareData yT80 yT109 yT82 yT111) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT52 : Subdivision specT :=
  .box (degrees 448 672) (degrees 512 688) (squareData yT109 yT137 yT110 yT138) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT53 : Subdivision specT :=
  .box (degrees 448 688) (degrees 512 704) (squareData yT110 yT138 yT111 yT139) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT54 : Subdivision specT :=
  .box (degrees 256 704) (degrees 320 720) (squareData yT44 yT66 yT45 yT67) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT55 : Subdivision specT :=
  .box (degrees 320 704) (degrees 384 720) (squareData yT66 yT82 yT67 yT83) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT56 : Subdivision specT :=
  .box (degrees 256 720) (degrees 320 736) (squareData yT45 yT67 yT46 yT68) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT57 : Subdivision specT :=
  .box (degrees 320 720) (degrees 384 736) (squareData yT67 yT83 yT68 yT84) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT58 : Subdivision specT :=
  .box (degrees 256 736) (degrees 320 752) (squareData yT46 yT68 yT47 yT69) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT59 : Subdivision specT :=
  .box (degrees 320 736) (degrees 384 752) (squareData yT68 yT84 yT69 yT85) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT60 : Subdivision specT :=
  .box (degrees 256 752) (degrees 384 768) (squareData yT47 yT85 yT48 yT86) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT61 : Subdivision specT :=
  .box (degrees 384 704) (degrees 448 720) (squareData yT82 yT111 yT83 yT112) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT62 : Subdivision specT :=
  .box (degrees 384 720) (degrees 448 736) (squareData yT83 yT112 yT84 yT113) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT63 : Subdivision specT :=
  .box (degrees 448 704) (degrees 512 720) (squareData yT111 yT139 yT112 yT140) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT64 : Subdivision specT :=
  .box (degrees 448 720) (degrees 512 736) (squareData yT112 yT140 yT113 yT141) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT65 : Subdivision specT :=
  .box (degrees 384 736) (degrees 416 752) (squareData yT84 yT101 yT85 yT102) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT66 : Subdivision specT :=
  .box (degrees 416 736) (degrees 448 752) (squareData yT101 yT113 yT102 yT115) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT67 : Subdivision specT :=
  .box (degrees 384 752) (degrees 416 768) (squareData yT85 yT102 yT86 yT104) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT68 : Subdivision specT :=
  .box (degrees 416 752) (degrees 448 760) (squareData yT102 yT115 yT103 yT116) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT69 : Subdivision specT :=
  .box (degrees 416 760) (degrees 448 768) (squareData yT103 yT116 yT104 yT117) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT70 : Subdivision specT :=
  .box (degrees 448 736) (degrees 480 744) (squareData yT113 yT124 yT114 yT125) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT71 : Subdivision specT :=
  .box (degrees 448 744) (degrees 480 752) (squareData yT114 yT125 yT115 yT126) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT72 : Subdivision specT :=
  .box (degrees 480 736) (degrees 512 752) (squareData yT124 yT141 yT126 yT142) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT73 : Subdivision specT :=
  .box (degrees 448 752) (degrees 480 760) (squareData yT115 yT126 yT116 yT127) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT74 : Subdivision specT :=
  .box (degrees 448 760) (degrees 480 768) (squareData yT116 yT127 yT117 yT128) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT75 : Subdivision specT :=
  .box (degrees 480 752) (degrees 512 768) (squareData yT126 yT142 yT128 yT143) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT76 : Subdivision specT :=
  .box (degrees 256 768) (degrees 320 784) (squareData yT48 yT70 yT49 yT71) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT77 : Subdivision specT :=
  .box (degrees 320 768) (degrees 384 784) (squareData yT70 yT86 yT71 yT87) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT78 : Subdivision specT :=
  .box (degrees 256 784) (degrees 320 800) (squareData yT49 yT71 yT50 yT72) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT79 : Subdivision specT :=
  .box (degrees 320 784) (degrees 384 800) (squareData yT71 yT87 yT72 yT88) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT80 : Subdivision specT :=
  .box (degrees 256 800) (degrees 320 816) (squareData yT50 yT72 yT51 yT73) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT81 : Subdivision specT :=
  .box (degrees 320 800) (degrees 384 816) (squareData yT72 yT88 yT73 yT89) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT82 : Subdivision specT :=
  .box (degrees 256 816) (degrees 320 832) (squareData yT51 yT73 yT52 yT74) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT83 : Subdivision specT :=
  .box (degrees 320 816) (degrees 384 832) (squareData yT73 yT89 yT74 yT90) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT84 : Subdivision specT :=
  .box (degrees 384 768) (degrees 448 784) (squareData yT86 yT117 yT87 yT118) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT85 : Subdivision specT :=
  .box (degrees 384 784) (degrees 448 800) (squareData yT87 yT118 yT88 yT119) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT86 : Subdivision specT :=
  .box (degrees 448 768) (degrees 512 784) (squareData yT117 yT143 yT118 yT144) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT87 : Subdivision specT :=
  .box (degrees 448 784) (degrees 512 800) (squareData yT118 yT144 yT119 yT145) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT88 : Subdivision specT :=
  .box (degrees 384 800) (degrees 448 816) (squareData yT88 yT119 yT89 yT120) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT89 : Subdivision specT :=
  .box (degrees 384 816) (degrees 448 832) (squareData yT89 yT120 yT90 yT121) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT90 : Subdivision specT :=
  .box (degrees 448 800) (degrees 512 816) (squareData yT119 yT145 yT120 yT146) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT91 : Subdivision specT :=
  .box (degrees 448 816) (degrees 512 832) (squareData yT120 yT146 yT121 yT147) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT92 : Subdivision specT :=
  .box (degrees 256 832) (degrees 384 848) (squareData yT52 yT90 yT53 yT91) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT93 : Subdivision specT :=
  .box (degrees 256 848) (degrees 384 864) (squareData yT53 yT91 yT54 yT92) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT94 : Subdivision specT :=
  .box (degrees 384 832) (degrees 448 848) (squareData yT90 yT121 yT91 yT122) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT95 : Subdivision specT :=
  .box (degrees 384 848) (degrees 448 864) (squareData yT91 yT122 yT92 yT123) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT96 : Subdivision specT :=
  .box (degrees 448 832) (degrees 512 848) (squareData yT121 yT147 yT122 yT148) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT97 : Subdivision specT :=
  .box (degrees 448 848) (degrees 512 864) (squareData yT122 yT148 yT123 yT149) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT98 : Subdivision specT :=
  .box (degrees 256 864) (degrees 384 880) (squareData yT54 yT92 yT55 yT93) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT99 : Subdivision specT :=
  .box (degrees 256 880) (degrees 384 896) (squareData yT55 yT93 yT56 yT94) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT100 : Subdivision specT :=
  .box (degrees 384 864) (degrees 512 880) (squareData yT92 yT149 yT93 yT150) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT101 : Subdivision specT :=
  .box (degrees 384 880) (degrees 512 896) (squareData yT93 yT150 yT94 yT151) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT102 : Subdivision specT :=
  .box (degrees 256 896) (degrees 384 928) (squareData yT56 yT94 yT57 yT95) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT103 : Subdivision specT :=
  .box (degrees 384 896) (degrees 512 928) (squareData yT94 yT151 yT95 yT152) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT104 : Subdivision specT :=
  .box (degrees 256 928) (degrees 384 944) (squareData yT57 yT95 yT58 yT96) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT105 : Subdivision specT :=
  .box (degrees 256 944) (degrees 384 960) (squareData yT58 yT96 yT59 yT97) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT106 : Subdivision specT :=
  .box (degrees 384 928) (degrees 512 944) (squareData yT95 yT152 yT96 yT153) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT107 : Subdivision specT :=
  .box (degrees 384 944) (degrees 512 960) (squareData yT96 yT153 yT97 yT154) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT108 : Subdivision specT :=
  .box (degrees 256 960) (degrees 384 992) (squareData yT59 yT97 yT60 yT98) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT109 : Subdivision specT :=
  .box (degrees 384 960) (degrees 512 992) (squareData yT97 yT154 yT98 yT155) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT110 : Subdivision specT :=
  .box (degrees 256 992) (degrees 512 1008) (squareData yT60 yT155 yT61 yT156) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT111 : Subdivision specT :=
  .box (degrees 256 1008) (degrees 384 1024) (squareData yT61 yT99 yT62 yT100) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT112 : Subdivision specT :=
  .box (degrees 512 0) (degrees 640 256) (squareData yT129 yT175 yT130 yT176) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT113 : Subdivision specT :=
  .box (degrees 640 0) (degrees 704 256) (squareData yT175 yT194 yT176 yT195) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT114 : Subdivision specT :=
  .box (degrees 704 0) (degrees 768 256) (squareData yT194 yT211 yT195 yT212) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT115 : Subdivision specT :=
  .box (degrees 512 256) (degrees 640 384) (squareData yT130 yT176 yT131 yT177) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT116 : Subdivision specT :=
  .box (degrees 512 384) (degrees 576 512) (squareData yT131 yT160 yT132 yT161) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT117 : Subdivision specT :=
  .box (degrees 576 384) (degrees 640 512) (squareData yT160 yT177 yT161 yT178) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT118 : Subdivision specT :=
  .box (degrees 640 256) (degrees 704 384) (squareData yT176 yT195 yT177 yT196) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT119 : Subdivision specT :=
  .box (degrees 640 384) (degrees 704 512) (squareData yT177 yT196 yT178 yT197) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT120 : Subdivision specT :=
  .box (degrees 704 256) (degrees 768 384) (squareData yT195 yT212 yT196 yT213) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT121 : Subdivision specT :=
  .box (degrees 704 384) (degrees 768 512) (squareData yT196 yT213 yT197 yT214) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT122 : Subdivision specT :=
  .box (degrees 768 0) (degrees 832 256) (squareData yT211 yT229 yT212 yT230) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT123 : Subdivision specT :=
  .box (degrees 832 0) (degrees 896 256) (squareData yT229 yT242 yT230 yT243) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT124 : Subdivision specT :=
  .box (degrees 896 0) (degrees 960 256) (squareData yT242 yT256 yT243 yT257) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT125 : Subdivision specT :=
  .box (degrees 960 0) (degrees 992 256) (squareData yT256 yT263 yT257 yT264) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT126 : Subdivision specT :=
  .box (degrees 992 0) (degrees 1024 256) (squareData yT263 yT268 yT264 yT269) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT127 : Subdivision specT :=
  .box (degrees 768 256) (degrees 832 512) (squareData yT212 yT230 yT214 yT231) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT128 : Subdivision specT :=
  .box (degrees 832 256) (degrees 864 512) (squareData yT230 yT239 yT231 yT240) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT129 : Subdivision specT :=
  .box (degrees 864 256) (degrees 896 512) (squareData yT239 yT243 yT240 yT244) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT130 : Subdivision specT :=
  .box (degrees 896 256) (degrees 960 512) (squareData yT243 yT257 yT244 yT258) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT131 : Subdivision specT :=
  .box (degrees 960 256) (degrees 992 512) (squareData yT257 yT264 yT258 yT265) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT132 : Subdivision specT :=
  .box (degrees 992 256) (degrees 1024 512) (squareData yT264 yT269 yT265 yT270) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT133 : Subdivision specT :=
  .box (degrees 512 512) (degrees 576 576) (squareData yT132 yT161 yT133 yT162) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT134 : Subdivision specT :=
  .box (degrees 576 512) (degrees 640 576) (squareData yT161 yT178 yT162 yT179) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT135 : Subdivision specT :=
  .box (degrees 512 576) (degrees 576 608) (squareData yT133 yT162 yT134 yT163) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT136 : Subdivision specT :=
  .box (degrees 512 608) (degrees 576 640) (squareData yT134 yT163 yT135 yT164) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT137 : Subdivision specT :=
  .box (degrees 576 576) (degrees 640 608) (squareData yT162 yT179 yT163 yT180) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT138 : Subdivision specT :=
  .box (degrees 576 608) (degrees 640 640) (squareData yT163 yT180 yT164 yT181) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT139 : Subdivision specT :=
  .box (degrees 640 512) (degrees 704 576) (squareData yT178 yT197 yT179 yT198) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT140 : Subdivision specT :=
  .box (degrees 640 576) (degrees 704 640) (squareData yT179 yT198 yT181 yT199) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT141 : Subdivision specT :=
  .box (degrees 704 512) (degrees 768 576) (squareData yT197 yT214 yT198 yT215) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT142 : Subdivision specT :=
  .box (degrees 704 576) (degrees 768 640) (squareData yT198 yT215 yT199 yT216) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT143 : Subdivision specT :=
  .box (degrees 512 640) (degrees 576 672) (squareData yT135 yT164 yT137 yT165) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT144 : Subdivision specT :=
  .box (degrees 512 672) (degrees 544 704) (squareData yT137 yT157 yT139 yT158) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT145 : Subdivision specT :=
  .box (degrees 544 672) (degrees 576 704) (squareData yT157 yT165 yT158 yT166) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT146 : Subdivision specT :=
  .box (degrees 576 640) (degrees 640 672) (squareData yT164 yT181 yT165 yT182) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT147 : Subdivision specT :=
  .box (degrees 576 672) (degrees 640 704) (squareData yT165 yT182 yT166 yT183) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT148 : Subdivision specT :=
  .box (degrees 512 704) (degrees 544 736) (squareData yT139 yT158 yT141 yT159) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT149 : Subdivision specT :=
  .box (degrees 544 704) (degrees 576 736) (squareData yT158 yT166 yT159 yT167) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT150 : Subdivision specT :=
  .box (degrees 512 736) (degrees 576 752) (squareData yT141 yT167 yT142 yT168) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT151 : Subdivision specT :=
  .box (degrees 512 752) (degrees 576 768) (squareData yT142 yT168 yT143 yT169) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT152 : Subdivision specT :=
  .box (degrees 576 704) (degrees 640 736) (squareData yT166 yT183 yT167 yT184) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT153 : Subdivision specT :=
  .box (degrees 576 736) (degrees 640 768) (squareData yT167 yT184 yT169 yT185) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT154 : Subdivision specT :=
  .box (degrees 640 640) (degrees 704 672) (squareData yT181 yT199 yT182 yT200) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT155 : Subdivision specT :=
  .box (degrees 640 672) (degrees 704 704) (squareData yT182 yT200 yT183 yT201) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT156 : Subdivision specT :=
  .box (degrees 640 704) (degrees 704 736) (squareData yT183 yT201 yT184 yT202) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT157 : Subdivision specT :=
  .box (degrees 640 736) (degrees 704 768) (squareData yT184 yT202 yT185 yT203) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT158 : Subdivision specT :=
  .box (degrees 704 640) (degrees 736 704) (squareData yT199 yT209 yT201 yT210) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT159 : Subdivision specT :=
  .box (degrees 736 640) (degrees 768 704) (squareData yT209 yT216 yT210 yT217) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT160 : Subdivision specT :=
  .box (degrees 704 704) (degrees 768 736) (squareData yT201 yT217 yT202 yT218) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT161 : Subdivision specT :=
  .box (degrees 704 736) (degrees 768 768) (squareData yT202 yT218 yT203 yT219) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT162 : Subdivision specT :=
  .box (degrees 512 768) (degrees 576 784) (squareData yT143 yT169 yT144 yT170) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT163 : Subdivision specT :=
  .box (degrees 512 784) (degrees 576 800) (squareData yT144 yT170 yT145 yT171) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT164 : Subdivision specT :=
  .box (degrees 576 768) (degrees 640 800) (squareData yT169 yT185 yT171 yT186) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT165 : Subdivision specT :=
  .box (degrees 512 800) (degrees 576 832) (squareData yT145 yT171 yT147 yT172) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT166 : Subdivision specT :=
  .box (degrees 576 800) (degrees 640 832) (squareData yT171 yT186 yT172 yT187) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT167 : Subdivision specT :=
  .box (degrees 640 768) (degrees 704 800) (squareData yT185 yT203 yT186 yT204) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT168 : Subdivision specT :=
  .box (degrees 640 800) (degrees 704 832) (squareData yT186 yT204 yT187 yT205) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT169 : Subdivision specT :=
  .box (degrees 704 768) (degrees 768 800) (squareData yT203 yT219 yT204 yT220) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT170 : Subdivision specT :=
  .box (degrees 704 800) (degrees 768 832) (squareData yT204 yT220 yT205 yT221) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT171 : Subdivision specT :=
  .box (degrees 512 832) (degrees 576 864) (squareData yT147 yT172 yT149 yT173) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT172 : Subdivision specT :=
  .box (degrees 576 832) (degrees 640 864) (squareData yT172 yT187 yT173 yT188) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT173 : Subdivision specT :=
  .box (degrees 512 864) (degrees 576 896) (squareData yT149 yT173 yT151 yT174) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT174 : Subdivision specT :=
  .box (degrees 576 864) (degrees 640 896) (squareData yT173 yT188 yT174 yT189) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT175 : Subdivision specT :=
  .box (degrees 640 832) (degrees 704 864) (squareData yT187 yT205 yT188 yT206) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT176 : Subdivision specT :=
  .box (degrees 640 864) (degrees 704 896) (squareData yT188 yT206 yT189 yT207) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT177 : Subdivision specT :=
  .box (degrees 704 832) (degrees 768 864) (squareData yT205 yT221 yT206 yT222) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT178 : Subdivision specT :=
  .box (degrees 704 864) (degrees 768 896) (squareData yT206 yT222 yT207 yT223) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT179 : Subdivision specT :=
  .box (degrees 512 896) (degrees 640 928) (squareData yT151 yT189 yT152 yT190) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT180 : Subdivision specT :=
  .box (degrees 512 928) (degrees 640 960) (squareData yT152 yT190 yT154 yT191) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT181 : Subdivision specT :=
  .box (degrees 640 896) (degrees 704 928) (squareData yT189 yT207 yT190 yT208) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT182 : Subdivision specT :=
  .box (degrees 704 896) (degrees 768 928) (squareData yT207 yT223 yT208 yT224) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT183 : Subdivision specT :=
  .box (degrees 640 928) (degrees 768 960) (squareData yT190 yT224 yT191 yT225) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT184 : Subdivision specT :=
  .box (degrees 512 960) (degrees 640 992) (squareData yT154 yT191 yT155 yT192) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT185 : Subdivision specT :=
  .box (degrees 640 960) (degrees 768 992) (squareData yT191 yT225 yT192 yT226) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT186 : Subdivision specT :=
  .box (degrees 512 992) (degrees 640 1008) (squareData yT155 yT192 yT156 yT193) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT187 : Subdivision specT :=
  .box (degrees 768 512) (degrees 800 640) (squareData yT214 yT227 yT216 yT228) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT188 : Subdivision specT :=
  .box (degrees 800 512) (degrees 832 640) (squareData yT227 yT231 yT228 yT232) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT189 : Subdivision specT :=
  .box (degrees 768 640) (degrees 832 704) (squareData yT216 yT232 yT217 yT233) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT190 : Subdivision specT :=
  .box (degrees 768 704) (degrees 832 768) (squareData yT217 yT233 yT219 yT234) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT191 : Subdivision specT :=
  .box (degrees 832 512) (degrees 864 640) (squareData yT231 yT240 yT232 yT241) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT192 : Subdivision specT :=
  .box (degrees 864 512) (degrees 896 640) (squareData yT240 yT244 yT241 yT245) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT193 : Subdivision specT :=
  .box (degrees 832 640) (degrees 896 704) (squareData yT232 yT245 yT233 yT246) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT194 : Subdivision specT :=
  .box (degrees 832 704) (degrees 896 768) (squareData yT233 yT246 yT234 yT247) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT195 : Subdivision specT :=
  .box (degrees 896 512) (degrees 928 640) (squareData yT244 yT251 yT245 yT252) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT196 : Subdivision specT :=
  .box (degrees 928 512) (degrees 960 640) (squareData yT251 yT258 yT252 yT259) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT197 : Subdivision specT :=
  .box (degrees 896 640) (degrees 928 768) (squareData yT245 yT252 yT247 yT253) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT198 : Subdivision specT :=
  .box (degrees 928 640) (degrees 960 768) (squareData yT252 yT259 yT253 yT260) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT199 : Subdivision specT :=
  .box (degrees 960 512) (degrees 992 640) (squareData yT258 yT265 yT259 yT266) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT200 : Subdivision specT :=
  .box (degrees 960 640) (degrees 992 768) (squareData yT259 yT266 yT260 yT267) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT201 : Subdivision specT :=
  .box (degrees 992 512) (degrees 1024 640) (squareData yT265 yT270 yT266 yT271) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT202 : Subdivision specT :=
  .box (degrees 768 768) (degrees 832 800) (squareData yT219 yT234 yT220 yT235) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT203 : Subdivision specT :=
  .box (degrees 768 800) (degrees 832 832) (squareData yT220 yT235 yT221 yT236) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT204 : Subdivision specT :=
  .box (degrees 768 832) (degrees 832 896) (squareData yT221 yT236 yT223 yT237) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT205 : Subdivision specT :=
  .box (degrees 832 768) (degrees 896 832) (squareData yT234 yT247 yT236 yT248) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT206 : Subdivision specT :=
  .box (degrees 832 832) (degrees 896 896) (squareData yT236 yT248 yT237 yT249) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT207 : Subdivision specT :=
  .box (degrees 768 896) (degrees 832 960) (squareData yT223 yT237 yT225 yT238) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT208 : Subdivision specT :=
  .box (degrees 832 896) (degrees 896 960) (squareData yT237 yT249 yT238 yT250) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT209 : Subdivision specT :=
  .box (degrees 896 768) (degrees 960 832) (squareData yT247 yT260 yT248 yT261) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT210 : Subdivision specT :=
  .box (degrees 896 832) (degrees 928 896) (squareData yT248 yT254 yT249 yT255) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bT211 : Subdivision specT :=
  .box (degrees 928 832) (degrees 960 896) (squareData yT254 yT261 yT255 yT262) (by decide +kernel)
def treeT : Subdivision specT :=
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bT0
  bT1)
  (.fork 1 bT2
  (.fork 0 bT3
  (.fork 1 bT4
  bT5))))
  (.fork 0 (.fork 1 (.fork 1 (.fork 1 bT6
  bT7)
  (.fork 1 (.fork 1 bT8
  (.fork 0 bT9
  bT10))
  (.fork 1 (.fork 0 (.fork 1 bT11
  bT12)
  bT13)
  (.fork 0 bT14
  (.fork 1 bT15
  bT16)))))
  (.fork 1 (.fork 1 (.fork 1 (.fork 0 (.fork 1 bT17
  (.fork 1 bT18
  bT19))
  (.fork 1 bT20
  bT21))
  (.fork 1 (.fork 0 (.fork 1 bT22
  bT23)
  bT24)
  (.fork 0 bT25
  bT26)))
  (.fork 1 (.fork 1 bT27
  bT28)
  (.fork 1 bT29
  bT30)))
  (.fork 1 (.fork 1 bT31
  bT32)
  (.fork 1 bT33
  (.fork 1 bT34
  bT35)))))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 bT36
  bT37)
  (.fork 1 bT38
  (.fork 0 bT39
  (.fork 1 bT40
  bT41))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bT42
  bT43)
  (.fork 1 (.fork 0 bT44
  bT45)
  (.fork 0 bT46
  bT47)))
  (.fork 1 (.fork 0 bT48
  (.fork 1 bT49
  bT50))
  (.fork 0 bT51
  (.fork 1 bT52
  bT53))))
  (.fork 0 (.fork 1 (.fork 1 (.fork 0 bT54
  bT55)
  (.fork 0 bT56
  bT57))
  (.fork 1 (.fork 0 bT58
  bT59)
  bT60))
  (.fork 1 (.fork 0 (.fork 1 bT61
  bT62)
  (.fork 1 bT63
  bT64))
  (.fork 0 (.fork 1 (.fork 0 bT65
  bT66)
  (.fork 0 bT67
  (.fork 1 bT68
  bT69)))
  (.fork 1 (.fork 0 (.fork 1 bT70
  bT71)
  bT72)
  (.fork 0 (.fork 1 bT73
  bT74)
  bT75)))))))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 (.fork 1 (.fork 0 bT76
  bT77)
  (.fork 0 bT78
  bT79))
  (.fork 1 (.fork 0 bT80
  bT81)
  (.fork 0 bT82
  bT83)))
  (.fork 1 (.fork 0 (.fork 1 bT84
  bT85)
  (.fork 1 bT86
  bT87))
  (.fork 0 (.fork 1 bT88
  bT89)
  (.fork 1 bT90
  bT91))))
  (.fork 1 (.fork 0 (.fork 1 bT92
  bT93)
  (.fork 0 (.fork 1 bT94
  bT95)
  (.fork 1 bT96
  bT97)))
  (.fork 0 (.fork 1 bT98
  bT99)
  (.fork 1 bT100
  bT101))))
  (.fork 1 (.fork 1 (.fork 0 bT102
  bT103)
  (.fork 0 (.fork 1 bT104
  bT105)
  (.fork 1 bT106
  bT107)))
  (.fork 1 (.fork 0 bT108
  bT109)
  (.fork 1 bT110
  (.fork 0 bT111
  .discard))))))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bT112
  (.fork 0 bT113
  bT114))
  (.fork 0 (.fork 1 bT115
  (.fork 0 bT116
  bT117))
  (.fork 0 (.fork 1 bT118
  bT119)
  (.fork 1 bT120
  bT121))))
  (.fork 1 (.fork 0 (.fork 0 bT122
  bT123)
  (.fork 0 bT124
  (.fork 0 bT125
  bT126)))
  (.fork 0 (.fork 0 bT127
  (.fork 0 bT128
  bT129))
  (.fork 0 bT130
  (.fork 0 bT131
  bT132)))))
  (.fork 0 (.fork 1 (.fork 1 (.fork 0 (.fork 1 (.fork 0 bT133
  bT134)
  (.fork 0 (.fork 1 bT135
  bT136)
  (.fork 1 bT137
  bT138)))
  (.fork 0 (.fork 1 bT139
  bT140)
  (.fork 1 bT141
  bT142)))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bT143
  (.fork 0 bT144
  bT145))
  (.fork 1 bT146
  bT147))
  (.fork 0 (.fork 1 (.fork 0 bT148
  bT149)
  (.fork 1 bT150
  bT151))
  (.fork 1 bT152
  bT153)))
  (.fork 0 (.fork 1 (.fork 1 bT154
  bT155)
  (.fork 1 bT156
  bT157))
  (.fork 1 (.fork 0 bT158
  bT159)
  (.fork 1 bT160
  bT161)))))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bT162
  bT163)
  bT164)
  (.fork 0 bT165
  bT166))
  (.fork 0 (.fork 1 bT167
  bT168)
  (.fork 1 bT169
  bT170)))
  (.fork 0 (.fork 1 (.fork 0 bT171
  bT172)
  (.fork 0 bT173
  bT174))
  (.fork 0 (.fork 1 bT175
  bT176)
  (.fork 1 bT177
  bT178))))
  (.fork 1 (.fork 0 (.fork 1 bT179
  bT180)
  (.fork 1 (.fork 0 bT181
  bT182)
  bT183))
  (.fork 1 (.fork 0 bT184
  bT185)
  (.fork 0 (.fork 1 bT186
  .discard)
  .discard)))))
  (.fork 1 (.fork 0 (.fork 0 (.fork 1 (.fork 0 bT187
  bT188)
  (.fork 1 bT189
  bT190))
  (.fork 1 (.fork 0 bT191
  bT192)
  (.fork 1 bT193
  bT194)))
  (.fork 0 (.fork 1 (.fork 0 bT195
  bT196)
  (.fork 0 bT197
  bT198))
  (.fork 0 (.fork 1 bT199
  bT200)
  (.fork 1 bT201
  .discard))))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 1 bT202
  bT203)
  bT204)
  (.fork 1 bT205
  bT206))
  (.fork 1 (.fork 0 bT207
  bT208)
  .discard))
  (.fork 1 (.fork 0 (.fork 1 bT209
  (.fork 0 bT210
  bT211))
  .discard)
  .discard))))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem closedT : specT.RuledOut domainT :=
  proveDomain soundT treeT (by decide +kernel)

end MaxTerm513
