import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD2
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD3
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD4
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD5
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD6
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD7
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD8
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD9
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD10
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD11
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsD12

noncomputable section
namespace MaxTerm513
open Packed Box

set_option maxHeartbeats 5000000 in
def bD0 : Subdivision specD :=
  .box (degrees 0 0) (degrees 128 128) (squareData yD0 yD114 yD1 yD115) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD1 : Subdivision specD :=
  .box (degrees 0 128) (degrees 128 192) (squareData yD1 yD115 yD2 yD116) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD2 : Subdivision specD :=
  .box (degrees 0 192) (degrees 64 256) (squareData yD2 yD38 yD3 yD39) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD3 : Subdivision specD :=
  .box (degrees 64 192) (degrees 96 256) (squareData yD38 yD76 yD39 yD77) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD4 : Subdivision specD :=
  .box (degrees 96 192) (degrees 128 256) (squareData yD76 yD116 yD77 yD117) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD5 : Subdivision specD :=
  .box (degrees 128 0) (degrees 192 128) (squareData yD114 yD174 yD115 yD175) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD6 : Subdivision specD :=
  .box (degrees 192 0) (degrees 256 128) (squareData yD174 yD214 yD175 yD215) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD7 : Subdivision specD :=
  .box (degrees 128 128) (degrees 192 192) (squareData yD115 yD175 yD116 yD176) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD8 : Subdivision specD :=
  .box (degrees 192 128) (degrees 256 192) (squareData yD175 yD215 yD176 yD216) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD9 : Subdivision specD :=
  .box (degrees 128 192) (degrees 160 256) (squareData yD116 yD152 yD117 yD153) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD10 : Subdivision specD :=
  .box (degrees 160 192) (degrees 192 256) (squareData yD152 yD176 yD153 yD178) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD11 : Subdivision specD :=
  .box (degrees 192 192) (degrees 256 224) (squareData yD176 yD216 yD177 yD217) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD12 : Subdivision specD :=
  .box (degrees 192 224) (degrees 256 256) (squareData yD177 yD217 yD178 yD218) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD13 : Subdivision specD :=
  .box (degrees 0 256) (degrees 64 288) (squareData yD3 yD39 yD4 yD40) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD14 : Subdivision specD :=
  .box (degrees 0 288) (degrees 32 320) (squareData yD4 yD27 yD5 yD29) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD15 : Subdivision specD :=
  .box (degrees 32 288) (degrees 64 304) (squareData yD27 yD40 yD28 yD41) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD16 : Subdivision specD :=
  .box (degrees 32 304) (degrees 64 320) (squareData yD28 yD41 yD29 yD42) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD17 : Subdivision specD :=
  .box (degrees 64 256) (degrees 96 288) (squareData yD39 yD77 yD40 yD78) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD18 : Subdivision specD :=
  .box (degrees 96 256) (degrees 128 288) (squareData yD77 yD117 yD78 yD118) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD19 : Subdivision specD :=
  .box (degrees 64 288) (degrees 96 320) (squareData yD40 yD78 yD42 yD79) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD20 : Subdivision specD :=
  .box (degrees 96 288) (degrees 128 320) (squareData yD78 yD118 yD79 yD120) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD21 : Subdivision specD :=
  .box (degrees 0 320) (degrees 32 336) (squareData yD5 yD29 yD6 yD30) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD22 : Subdivision specD :=
  .box (degrees 32 320) (degrees 64 336) (squareData yD29 yD42 yD30 yD43) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD23 : Subdivision specD :=
  .box (degrees 0 336) (degrees 64 352) (squareData yD6 yD43 yD7 yD44) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD24 : Subdivision specD :=
  .box (degrees 0 352) (degrees 64 384) (squareData yD7 yD44 yD8 yD45) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD25 : Subdivision specD :=
  .box (degrees 64 320) (degrees 96 352) (squareData yD42 yD79 yD44 yD80) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD26 : Subdivision specD :=
  .box (degrees 96 320) (degrees 128 352) (squareData yD79 yD120 yD80 yD122) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD27 : Subdivision specD :=
  .box (degrees 64 352) (degrees 96 384) (squareData yD44 yD80 yD45 yD81) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD28 : Subdivision specD :=
  .box (degrees 96 352) (degrees 128 384) (squareData yD80 yD122 yD81 yD124) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD29 : Subdivision specD :=
  .box (degrees 128 256) (degrees 160 288) (squareData yD117 yD153 yD118 yD154) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD30 : Subdivision specD :=
  .box (degrees 160 256) (degrees 192 288) (squareData yD153 yD178 yD154 yD179) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD31 : Subdivision specD :=
  .box (degrees 128 288) (degrees 160 304) (squareData yD118 yD154 yD119 yD155) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD32 : Subdivision specD :=
  .box (degrees 128 304) (degrees 160 320) (squareData yD119 yD155 yD120 yD156) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD33 : Subdivision specD :=
  .box (degrees 160 288) (degrees 192 304) (squareData yD154 yD179 yD155 yD180) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD34 : Subdivision specD :=
  .box (degrees 160 304) (degrees 192 320) (squareData yD155 yD180 yD156 yD181) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD35 : Subdivision specD :=
  .box (degrees 192 256) (degrees 224 288) (squareData yD178 yD199 yD179 yD200) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD36 : Subdivision specD :=
  .box (degrees 224 256) (degrees 256 288) (squareData yD199 yD218 yD200 yD219) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD37 : Subdivision specD :=
  .box (degrees 192 288) (degrees 224 304) (squareData yD179 yD200 yD180 yD201) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD38 : Subdivision specD :=
  .box (degrees 192 304) (degrees 224 320) (squareData yD180 yD201 yD181 yD202) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD39 : Subdivision specD :=
  .box (degrees 224 288) (degrees 256 304) (squareData yD200 yD219 yD201 yD220) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD40 : Subdivision specD :=
  .box (degrees 224 304) (degrees 256 320) (squareData yD201 yD220 yD202 yD221) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD41 : Subdivision specD :=
  .box (degrees 128 320) (degrees 160 336) (squareData yD120 yD156 yD121 yD157) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD42 : Subdivision specD :=
  .box (degrees 128 336) (degrees 160 352) (squareData yD121 yD157 yD122 yD158) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD43 : Subdivision specD :=
  .box (degrees 160 320) (degrees 192 336) (squareData yD156 yD181 yD157 yD182) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD44 : Subdivision specD :=
  .box (degrees 160 336) (degrees 192 352) (squareData yD157 yD182 yD158 yD183) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD45 : Subdivision specD :=
  .box (degrees 128 352) (degrees 144 368) (squareData yD122 yD147 yD123 yD148) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD46 : Subdivision specD :=
  .box (degrees 144 352) (degrees 160 368) (squareData yD147 yD158 yD148 yD159) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD47 : Subdivision specD :=
  .box (degrees 128 368) (degrees 144 384) (squareData yD123 yD148 yD124 yD149) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD48 : Subdivision specD :=
  .box (degrees 144 368) (degrees 160 384) (squareData yD148 yD159 yD149 yD160) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD49 : Subdivision specD :=
  .box (degrees 160 352) (degrees 192 368) (squareData yD158 yD183 yD159 yD184) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD50 : Subdivision specD :=
  .box (degrees 160 368) (degrees 192 384) (squareData yD159 yD184 yD160 yD185) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD51 : Subdivision specD :=
  .box (degrees 192 320) (degrees 224 336) (squareData yD181 yD202 yD182 yD203) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD52 : Subdivision specD :=
  .box (degrees 192 336) (degrees 224 352) (squareData yD182 yD203 yD183 yD204) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD53 : Subdivision specD :=
  .box (degrees 224 320) (degrees 256 336) (squareData yD202 yD221 yD203 yD222) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD54 : Subdivision specD :=
  .box (degrees 224 336) (degrees 256 352) (squareData yD203 yD222 yD204 yD223) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD55 : Subdivision specD :=
  .box (degrees 192 352) (degrees 224 368) (squareData yD183 yD204 yD184 yD205) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD56 : Subdivision specD :=
  .box (degrees 192 368) (degrees 224 384) (squareData yD184 yD205 yD185 yD206) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD57 : Subdivision specD :=
  .box (degrees 224 352) (degrees 256 368) (squareData yD204 yD223 yD205 yD224) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD58 : Subdivision specD :=
  .box (degrees 224 368) (degrees 256 384) (squareData yD205 yD224 yD206 yD225) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD59 : Subdivision specD :=
  .box (degrees 0 384) (degrees 64 416) (squareData yD8 yD45 yD9 yD47) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD60 : Subdivision specD :=
  .box (degrees 0 416) (degrees 32 448) (squareData yD9 yD31 yD10 yD32) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD61 : Subdivision specD :=
  .box (degrees 32 416) (degrees 64 448) (squareData yD31 yD47 yD32 yD50) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD62 : Subdivision specD :=
  .box (degrees 64 384) (degrees 96 400) (squareData yD45 yD81 yD46 yD82) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD63 : Subdivision specD :=
  .box (degrees 64 400) (degrees 80 416) (squareData yD46 yD63 yD47 yD64) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD64 : Subdivision specD :=
  .box (degrees 80 400) (degrees 96 416) (squareData yD63 yD82 yD64 yD83) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD65 : Subdivision specD :=
  .box (degrees 96 384) (degrees 128 400) (squareData yD81 yD124 yD82 yD125) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD66 : Subdivision specD :=
  .box (degrees 96 400) (degrees 112 416) (squareData yD82 yD105 yD83 yD106) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD67 : Subdivision specD :=
  .box (degrees 112 400) (degrees 128 416) (squareData yD105 yD125 yD106 yD126) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD68 : Subdivision specD :=
  .box (degrees 64 416) (degrees 96 424) (squareData yD47 yD83 yD48 yD84) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD69 : Subdivision specD :=
  .box (degrees 64 424) (degrees 96 432) (squareData yD48 yD84 yD49 yD85) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD70 : Subdivision specD :=
  .box (degrees 64 432) (degrees 96 448) (squareData yD49 yD85 yD50 yD86) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD71 : Subdivision specD :=
  .box (degrees 96 416) (degrees 112 432) (squareData yD83 yD106 yD85 yD107) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD72 : Subdivision specD :=
  .box (degrees 112 416) (degrees 128 432) (squareData yD106 yD126 yD107 yD127) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD73 : Subdivision specD :=
  .box (degrees 96 432) (degrees 128 448) (squareData yD85 yD127 yD86 yD128) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD74 : Subdivision specD :=
  .box (degrees 0 448) (degrees 32 480) (squareData yD10 yD32 yD11 yD34) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD75 : Subdivision specD :=
  .box (degrees 32 448) (degrees 64 464) (squareData yD32 yD50 yD33 yD51) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD76 : Subdivision specD :=
  .box (degrees 32 464) (degrees 64 480) (squareData yD33 yD51 yD34 yD52) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD77 : Subdivision specD :=
  .box (degrees 0 480) (degrees 32 496) (squareData yD11 yD34 yD12 yD35) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD78 : Subdivision specD :=
  .box (degrees 32 480) (degrees 64 496) (squareData yD34 yD52 yD35 yD53) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD79 : Subdivision specD :=
  .box (degrees 0 496) (degrees 64 512) (squareData yD12 yD53 yD13 yD55) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD80 : Subdivision specD :=
  .box (degrees 64 448) (degrees 96 464) (squareData yD50 yD86 yD51 yD87) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD81 : Subdivision specD :=
  .box (degrees 64 464) (degrees 96 480) (squareData yD51 yD87 yD52 yD88) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD82 : Subdivision specD :=
  .box (degrees 96 448) (degrees 128 464) (squareData yD86 yD128 yD87 yD129) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD83 : Subdivision specD :=
  .box (degrees 96 464) (degrees 128 480) (squareData yD87 yD129 yD88 yD130) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD84 : Subdivision specD :=
  .box (degrees 64 480) (degrees 80 496) (squareData yD52 yD65 yD53 yD68) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD85 : Subdivision specD :=
  .box (degrees 80 480) (degrees 96 488) (squareData yD65 yD88 yD66 yD89) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD86 : Subdivision specD :=
  .box (degrees 80 488) (degrees 96 492) (squareData yD66 yD89 yD67 yD90) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD87 : Subdivision specD :=
  .box (degrees 80 492) (degrees 88 496) (squareData yD67 yD71 yD68 yD73) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD88 : Subdivision specD :=
  .box (degrees 88 492) (degrees 96 494) (squareData yD71 yD90 yD72 yD91) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD89 : Subdivision specD :=
  .box (degrees 88 494) (degrees 96 496) (squareData yD72 yD91 yD73 yD92) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD90 : Subdivision specD :=
  .box (degrees 64 496) (degrees 80 504) (squareData yD53 yD68 yD54 yD70) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD91 : Subdivision specD :=
  .box (degrees 80 496) (degrees 88 500) (squareData yD68 yD73 yD69 yD75) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD92 : Subdivision specD :=
  .box (degrees 88 496) (degrees 96 498) (squareData yD73 yD92 yD74 yD93) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD93 : Subdivision specD :=
  .box (degrees 88 498) (degrees 96 500) (squareData yD74 yD93 yD75 yD94) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD94 : Subdivision specD :=
  .box (degrees 80 500) (degrees 96 504) (squareData yD69 yD94 yD70 yD95) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD95 : Subdivision specD :=
  .box (degrees 64 504) (degrees 96 512) (squareData yD54 yD95 yD55 yD96) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD96 : Subdivision specD :=
  .box (degrees 96 480) (degrees 112 488) (squareData yD88 yD108 yD89 yD109) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD97 : Subdivision specD :=
  .box (degrees 96 488) (degrees 112 492) (squareData yD89 yD109 yD90 yD110) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD98 : Subdivision specD :=
  .box (degrees 96 492) (degrees 104 494) (squareData yD90 yD100 yD91 yD101) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD99 : Subdivision specD :=
  .box (degrees 96 494) (degrees 104 496) (squareData yD91 yD101 yD92 yD102) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD100 : Subdivision specD :=
  .box (degrees 104 492) (degrees 112 496) (squareData yD100 yD110 yD102 yD111) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD101 : Subdivision specD :=
  .box (degrees 112 480) (degrees 128 496) (squareData yD108 yD130 yD111 yD131) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD102 : Subdivision specD :=
  .box (degrees 96 496) (degrees 104 498) (squareData yD92 yD102 yD93 yD103) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD103 : Subdivision specD :=
  .box (degrees 96 498) (degrees 104 500) (squareData yD93 yD103 yD94 yD104) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD104 : Subdivision specD :=
  .box (degrees 104 496) (degrees 112 500) (squareData yD102 yD111 yD104 yD112) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD105 : Subdivision specD :=
  .box (degrees 96 500) (degrees 112 504) (squareData yD94 yD112 yD95 yD113) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD106 : Subdivision specD :=
  .box (degrees 112 496) (degrees 128 504) (squareData yD111 yD131 yD113 yD132) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD107 : Subdivision specD :=
  .box (degrees 96 504) (degrees 128 512) (squareData yD95 yD132 yD96 yD133) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD108 : Subdivision specD :=
  .box (degrees 128 384) (degrees 160 400) (squareData yD124 yD160 yD125 yD161) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD109 : Subdivision specD :=
  .box (degrees 128 400) (degrees 160 416) (squareData yD125 yD161 yD126 yD162) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD110 : Subdivision specD :=
  .box (degrees 160 384) (degrees 192 400) (squareData yD160 yD185 yD161 yD186) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD111 : Subdivision specD :=
  .box (degrees 160 400) (degrees 192 416) (squareData yD161 yD186 yD162 yD187) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD112 : Subdivision specD :=
  .box (degrees 128 416) (degrees 160 432) (squareData yD126 yD162 yD127 yD163) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD113 : Subdivision specD :=
  .box (degrees 128 432) (degrees 144 448) (squareData yD127 yD150 yD128 yD151) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD114 : Subdivision specD :=
  .box (degrees 144 432) (degrees 160 448) (squareData yD150 yD163 yD151 yD165) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD115 : Subdivision specD :=
  .box (degrees 160 416) (degrees 192 432) (squareData yD162 yD187 yD163 yD188) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD116 : Subdivision specD :=
  .box (degrees 160 432) (degrees 176 440) (squareData yD163 yD171 yD164 yD172) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD117 : Subdivision specD :=
  .box (degrees 160 440) (degrees 176 448) (squareData yD164 yD172 yD165 yD173) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD118 : Subdivision specD :=
  .box (degrees 176 432) (degrees 192 440) (squareData yD171 yD188 yD172 yD189) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD119 : Subdivision specD :=
  .box (degrees 176 440) (degrees 192 448) (squareData yD172 yD189 yD173 yD190) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD120 : Subdivision specD :=
  .box (degrees 192 384) (degrees 224 400) (squareData yD185 yD206 yD186 yD207) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD121 : Subdivision specD :=
  .box (degrees 192 400) (degrees 224 416) (squareData yD186 yD207 yD187 yD208) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD122 : Subdivision specD :=
  .box (degrees 224 384) (degrees 256 400) (squareData yD206 yD225 yD207 yD226) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD123 : Subdivision specD :=
  .box (degrees 224 400) (degrees 256 416) (squareData yD207 yD226 yD208 yD227) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD124 : Subdivision specD :=
  .box (degrees 192 416) (degrees 224 432) (squareData yD187 yD208 yD188 yD209) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD125 : Subdivision specD :=
  .box (degrees 192 432) (degrees 224 448) (squareData yD188 yD209 yD190 yD210) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD126 : Subdivision specD :=
  .box (degrees 224 416) (degrees 256 448) (squareData yD208 yD227 yD210 yD228) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD127 : Subdivision specD :=
  .box (degrees 128 448) (degrees 160 464) (squareData yD128 yD165 yD129 yD166) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD128 : Subdivision specD :=
  .box (degrees 128 464) (degrees 160 480) (squareData yD129 yD166 yD130 yD167) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD129 : Subdivision specD :=
  .box (degrees 160 448) (degrees 192 464) (squareData yD165 yD190 yD166 yD191) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD130 : Subdivision specD :=
  .box (degrees 160 464) (degrees 192 480) (squareData yD166 yD191 yD167 yD192) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD131 : Subdivision specD :=
  .box (degrees 128 480) (degrees 160 496) (squareData yD130 yD167 yD131 yD168) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD132 : Subdivision specD :=
  .box (degrees 128 496) (degrees 160 512) (squareData yD131 yD168 yD133 yD169) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD133 : Subdivision specD :=
  .box (degrees 160 480) (degrees 192 496) (squareData yD167 yD192 yD168 yD193) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD134 : Subdivision specD :=
  .box (degrees 160 496) (degrees 192 512) (squareData yD168 yD193 yD169 yD194) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD135 : Subdivision specD :=
  .box (degrees 192 448) (degrees 224 464) (squareData yD190 yD210 yD191 yD211) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD136 : Subdivision specD :=
  .box (degrees 192 464) (degrees 224 480) (squareData yD191 yD211 yD192 yD212) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD137 : Subdivision specD :=
  .box (degrees 224 448) (degrees 256 480) (squareData yD210 yD228 yD212 yD229) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD138 : Subdivision specD :=
  .box (degrees 192 480) (degrees 224 512) (squareData yD192 yD212 yD194 yD213) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD139 : Subdivision specD :=
  .box (degrees 224 480) (degrees 256 512) (squareData yD212 yD229 yD213 yD230) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD140 : Subdivision specD :=
  .box (degrees 256 0) (degrees 320 128) (squareData yD214 yD250 yD215 yD251) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD141 : Subdivision specD :=
  .box (degrees 320 0) (degrees 384 128) (squareData yD250 yD273 yD251 yD274) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD142 : Subdivision specD :=
  .box (degrees 256 128) (degrees 320 192) (squareData yD215 yD251 yD216 yD252) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD143 : Subdivision specD :=
  .box (degrees 256 192) (degrees 320 224) (squareData yD216 yD252 yD217 yD253) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD144 : Subdivision specD :=
  .box (degrees 256 224) (degrees 320 256) (squareData yD217 yD253 yD218 yD254) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD145 : Subdivision specD :=
  .box (degrees 320 128) (degrees 384 192) (squareData yD251 yD274 yD252 yD275) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD146 : Subdivision specD :=
  .box (degrees 320 192) (degrees 352 256) (squareData yD252 yD267 yD254 yD268) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD147 : Subdivision specD :=
  .box (degrees 352 192) (degrees 384 256) (squareData yD267 yD275 yD268 yD276) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD148 : Subdivision specD :=
  .box (degrees 384 0) (degrees 512 128) (squareData yD273 yD297 yD274 yD298) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD149 : Subdivision specD :=
  .box (degrees 384 128) (degrees 448 192) (squareData yD274 yD289 yD275 yD290) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD150 : Subdivision specD :=
  .box (degrees 384 192) (degrees 448 256) (squareData yD275 yD290 yD276 yD291) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD151 : Subdivision specD :=
  .box (degrees 448 128) (degrees 512 256) (squareData yD289 yD298 yD291 yD299) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD152 : Subdivision specD :=
  .box (degrees 256 256) (degrees 288 288) (squareData yD218 yD242 yD219 yD243) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD153 : Subdivision specD :=
  .box (degrees 256 288) (degrees 288 304) (squareData yD219 yD243 yD220 yD244) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD154 : Subdivision specD :=
  .box (degrees 256 304) (degrees 288 320) (squareData yD220 yD244 yD221 yD245) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD155 : Subdivision specD :=
  .box (degrees 288 256) (degrees 320 288) (squareData yD242 yD254 yD243 yD255) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD156 : Subdivision specD :=
  .box (degrees 288 288) (degrees 320 320) (squareData yD243 yD255 yD245 yD256) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD157 : Subdivision specD :=
  .box (degrees 256 320) (degrees 288 352) (squareData yD221 yD245 yD223 yD246) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD158 : Subdivision specD :=
  .box (degrees 288 320) (degrees 320 352) (squareData yD245 yD256 yD246 yD257) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD159 : Subdivision specD :=
  .box (degrees 256 352) (degrees 288 384) (squareData yD223 yD246 yD225 yD247) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD160 : Subdivision specD :=
  .box (degrees 288 352) (degrees 320 384) (squareData yD246 yD257 yD247 yD258) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD161 : Subdivision specD :=
  .box (degrees 320 256) (degrees 352 320) (squareData yD254 yD268 yD256 yD269) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD162 : Subdivision specD :=
  .box (degrees 352 256) (degrees 384 320) (squareData yD268 yD276 yD269 yD277) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD163 : Subdivision specD :=
  .box (degrees 320 320) (degrees 352 352) (squareData yD256 yD269 yD257 yD270) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD164 : Subdivision specD :=
  .box (degrees 320 352) (degrees 352 384) (squareData yD257 yD270 yD258 yD271) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD165 : Subdivision specD :=
  .box (degrees 352 320) (degrees 384 384) (squareData yD269 yD277 yD271 yD278) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD166 : Subdivision specD :=
  .box (degrees 256 384) (degrees 288 416) (squareData yD225 yD247 yD227 yD248) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD167 : Subdivision specD :=
  .box (degrees 288 384) (degrees 320 416) (squareData yD247 yD258 yD248 yD259) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD168 : Subdivision specD :=
  .box (degrees 256 416) (degrees 288 448) (squareData yD227 yD248 yD228 yD249) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD169 : Subdivision specD :=
  .box (degrees 288 416) (degrees 320 448) (squareData yD248 yD259 yD249 yD260) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD170 : Subdivision specD :=
  .box (degrees 320 384) (degrees 352 416) (squareData yD258 yD271 yD259 yD272) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD171 : Subdivision specD :=
  .box (degrees 352 384) (degrees 384 416) (squareData yD271 yD278 yD272 yD279) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD172 : Subdivision specD :=
  .box (degrees 320 416) (degrees 384 448) (squareData yD259 yD279 yD260 yD280) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD173 : Subdivision specD :=
  .box (degrees 256 448) (degrees 320 480) (squareData yD228 yD260 yD229 yD261) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD174 : Subdivision specD :=
  .box (degrees 256 480) (degrees 320 512) (squareData yD229 yD261 yD230 yD262) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD175 : Subdivision specD :=
  .box (degrees 320 448) (degrees 384 480) (squareData yD260 yD280 yD261 yD281) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD176 : Subdivision specD :=
  .box (degrees 320 480) (degrees 384 512) (squareData yD261 yD281 yD262 yD282) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD177 : Subdivision specD :=
  .box (degrees 384 256) (degrees 448 320) (squareData yD276 yD291 yD277 yD292) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD178 : Subdivision specD :=
  .box (degrees 384 320) (degrees 448 384) (squareData yD277 yD292 yD278 yD293) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD179 : Subdivision specD :=
  .box (degrees 448 256) (degrees 512 384) (squareData yD291 yD299 yD293 yD300) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD180 : Subdivision specD :=
  .box (degrees 384 384) (degrees 448 448) (squareData yD278 yD293 yD280 yD294) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD181 : Subdivision specD :=
  .box (degrees 448 384) (degrees 512 448) (squareData yD293 yD300 yD294 yD301) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD182 : Subdivision specD :=
  .box (degrees 384 448) (degrees 448 512) (squareData yD280 yD294 yD282 yD295) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD183 : Subdivision specD :=
  .box (degrees 448 448) (degrees 512 512) (squareData yD294 yD301 yD295 yD302) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD184 : Subdivision specD :=
  .box (degrees 0 512) (degrees 32 544) (squareData yD13 yD36 yD14 yD37) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD185 : Subdivision specD :=
  .box (degrees 32 512) (degrees 64 544) (squareData yD36 yD55 yD37 yD57) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD186 : Subdivision specD :=
  .box (degrees 0 544) (degrees 64 560) (squareData yD14 yD57 yD15 yD58) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD187 : Subdivision specD :=
  .box (degrees 0 560) (degrees 64 576) (squareData yD15 yD58 yD16 yD59) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD188 : Subdivision specD :=
  .box (degrees 64 512) (degrees 96 528) (squareData yD55 yD96 yD56 yD97) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD189 : Subdivision specD :=
  .box (degrees 64 528) (degrees 96 544) (squareData yD56 yD97 yD57 yD98) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD190 : Subdivision specD :=
  .box (degrees 96 512) (degrees 128 528) (squareData yD96 yD133 yD97 yD134) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD191 : Subdivision specD :=
  .box (degrees 96 528) (degrees 128 544) (squareData yD97 yD134 yD98 yD135) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD192 : Subdivision specD :=
  .box (degrees 64 544) (degrees 96 576) (squareData yD57 yD98 yD59 yD99) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD193 : Subdivision specD :=
  .box (degrees 96 544) (degrees 128 576) (squareData yD98 yD135 yD99 yD136) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD194 : Subdivision specD :=
  .box (degrees 0 576) (degrees 64 608) (squareData yD16 yD59 yD17 yD60) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD195 : Subdivision specD :=
  .box (degrees 64 576) (degrees 128 608) (squareData yD59 yD136 yD60 yD137) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD196 : Subdivision specD :=
  .box (degrees 0 608) (degrees 64 640) (squareData yD17 yD60 yD18 yD61) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD197 : Subdivision specD :=
  .box (degrees 64 608) (degrees 128 640) (squareData yD60 yD137 yD61 yD138) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD198 : Subdivision specD :=
  .box (degrees 128 512) (degrees 160 544) (squareData yD133 yD169 yD135 yD170) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD199 : Subdivision specD :=
  .box (degrees 160 512) (degrees 192 544) (squareData yD169 yD194 yD170 yD195) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD200 : Subdivision specD :=
  .box (degrees 128 544) (degrees 192 576) (squareData yD135 yD195 yD136 yD196) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD201 : Subdivision specD :=
  .box (degrees 192 512) (degrees 256 544) (squareData yD194 yD230 yD195 yD231) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD202 : Subdivision specD :=
  .box (degrees 192 544) (degrees 256 576) (squareData yD195 yD231 yD196 yD232) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD203 : Subdivision specD :=
  .box (degrees 128 576) (degrees 192 608) (squareData yD136 yD196 yD137 yD197) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD204 : Subdivision specD :=
  .box (degrees 128 608) (degrees 192 640) (squareData yD137 yD197 yD138 yD198) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD205 : Subdivision specD :=
  .box (degrees 192 576) (degrees 256 608) (squareData yD196 yD232 yD197 yD233) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD206 : Subdivision specD :=
  .box (degrees 192 608) (degrees 256 640) (squareData yD197 yD233 yD198 yD234) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD207 : Subdivision specD :=
  .box (degrees 0 640) (degrees 64 672) (squareData yD18 yD61 yD19 yD62) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD208 : Subdivision specD :=
  .box (degrees 64 640) (degrees 128 672) (squareData yD61 yD138 yD62 yD139) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD209 : Subdivision specD :=
  .box (degrees 0 672) (degrees 128 704) (squareData yD19 yD139 yD20 yD140) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD210 : Subdivision specD :=
  .box (degrees 128 640) (degrees 256 672) (squareData yD138 yD234 yD139 yD235) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD211 : Subdivision specD :=
  .box (degrees 128 672) (degrees 256 704) (squareData yD139 yD235 yD140 yD236) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD212 : Subdivision specD :=
  .box (degrees 0 704) (degrees 128 736) (squareData yD20 yD140 yD21 yD141) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD213 : Subdivision specD :=
  .box (degrees 0 736) (degrees 128 768) (squareData yD21 yD141 yD22 yD142) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD214 : Subdivision specD :=
  .box (degrees 128 704) (degrees 256 768) (squareData yD140 yD236 yD142 yD237) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD215 : Subdivision specD :=
  .box (degrees 0 768) (degrees 128 832) (squareData yD22 yD142 yD23 yD143) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD216 : Subdivision specD :=
  .box (degrees 128 768) (degrees 256 832) (squareData yD142 yD237 yD143 yD238) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD217 : Subdivision specD :=
  .box (degrees 0 832) (degrees 128 896) (squareData yD23 yD143 yD24 yD144) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD218 : Subdivision specD :=
  .box (degrees 128 832) (degrees 256 896) (squareData yD143 yD238 yD144 yD239) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD219 : Subdivision specD :=
  .box (degrees 0 896) (degrees 128 960) (squareData yD24 yD144 yD25 yD145) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD220 : Subdivision specD :=
  .box (degrees 128 896) (degrees 256 960) (squareData yD144 yD239 yD145 yD240) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD221 : Subdivision specD :=
  .box (degrees 0 960) (degrees 128 992) (squareData yD25 yD145 yD26 yD146) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD222 : Subdivision specD :=
  .box (degrees 128 960) (degrees 256 992) (squareData yD145 yD240 yD146 yD241) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD223 : Subdivision specD :=
  .box (degrees 256 512) (degrees 320 544) (squareData yD230 yD262 yD231 yD263) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD224 : Subdivision specD :=
  .box (degrees 256 544) (degrees 320 576) (squareData yD231 yD263 yD232 yD264) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD225 : Subdivision specD :=
  .box (degrees 320 512) (degrees 384 576) (squareData yD262 yD282 yD264 yD283) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD226 : Subdivision specD :=
  .box (degrees 256 576) (degrees 320 608) (squareData yD232 yD264 yD233 yD265) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD227 : Subdivision specD :=
  .box (degrees 256 608) (degrees 320 640) (squareData yD233 yD265 yD234 yD266) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD228 : Subdivision specD :=
  .box (degrees 320 576) (degrees 384 640) (squareData yD264 yD283 yD266 yD284) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD229 : Subdivision specD :=
  .box (degrees 384 512) (degrees 448 576) (squareData yD282 yD295 yD283 yD296) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD230 : Subdivision specD :=
  .box (degrees 448 512) (degrees 512 576) (squareData yD295 yD302 yD296 yD303) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD231 : Subdivision specD :=
  .box (degrees 384 576) (degrees 512 640) (squareData yD283 yD303 yD284 yD304) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD232 : Subdivision specD :=
  .box (degrees 256 640) (degrees 384 704) (squareData yD234 yD284 yD236 yD285) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD233 : Subdivision specD :=
  .box (degrees 256 704) (degrees 384 768) (squareData yD236 yD285 yD237 yD286) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD234 : Subdivision specD :=
  .box (degrees 384 640) (degrees 512 704) (squareData yD284 yD304 yD285 yD305) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD235 : Subdivision specD :=
  .box (degrees 384 704) (degrees 512 768) (squareData yD285 yD305 yD286 yD306) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD236 : Subdivision specD :=
  .box (degrees 256 768) (degrees 384 832) (squareData yD237 yD286 yD238 yD287) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD237 : Subdivision specD :=
  .box (degrees 256 832) (degrees 384 896) (squareData yD238 yD287 yD239 yD288) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD238 : Subdivision specD :=
  .box (degrees 384 768) (degrees 512 896) (squareData yD286 yD306 yD288 yD307) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD239 : Subdivision specD :=
  .box (degrees 256 896) (degrees 512 960) (squareData yD239 yD307 yD240 yD308) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD240 : Subdivision specD :=
  .box (degrees 512 0) (degrees 640 128) (squareData yD297 yD313 yD298 yD314) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD241 : Subdivision specD :=
  .box (degrees 512 128) (degrees 576 256) (squareData yD298 yD309 yD299 yD310) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD242 : Subdivision specD :=
  .box (degrees 576 128) (degrees 640 256) (squareData yD309 yD314 yD310 yD315) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD243 : Subdivision specD :=
  .box (degrees 640 0) (degrees 768 128) (squareData yD313 yD321 yD314 yD322) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD244 : Subdivision specD :=
  .box (degrees 640 128) (degrees 768 256) (squareData yD314 yD322 yD315 yD323) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD245 : Subdivision specD :=
  .box (degrees 512 256) (degrees 576 384) (squareData yD299 yD310 yD300 yD311) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD246 : Subdivision specD :=
  .box (degrees 576 256) (degrees 640 384) (squareData yD310 yD315 yD311 yD316) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD247 : Subdivision specD :=
  .box (degrees 512 384) (degrees 576 512) (squareData yD300 yD311 yD302 yD312) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD248 : Subdivision specD :=
  .box (degrees 576 384) (degrees 640 512) (squareData yD311 yD316 yD312 yD317) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD249 : Subdivision specD :=
  .box (degrees 640 256) (degrees 768 384) (squareData yD315 yD323 yD316 yD324) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD250 : Subdivision specD :=
  .box (degrees 640 384) (degrees 768 512) (squareData yD316 yD324 yD317 yD325) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD251 : Subdivision specD :=
  .box (degrees 768 0) (degrees 896 256) (squareData yD321 yD328 yD323 yD329) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD252 : Subdivision specD :=
  .box (degrees 896 0) (degrees 960 256) (squareData yD328 yD332 yD329 yD333) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD253 : Subdivision specD :=
  .box (degrees 960 0) (degrees 1024 256) (squareData yD332 yD335 yD333 yD336) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD254 : Subdivision specD :=
  .box (degrees 768 256) (degrees 896 512) (squareData yD323 yD329 yD325 yD330) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD255 : Subdivision specD :=
  .box (degrees 896 256) (degrees 960 512) (squareData yD329 yD333 yD330 yD334) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD256 : Subdivision specD :=
  .box (degrees 512 512) (degrees 640 640) (squareData yD302 yD317 yD304 yD318) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD257 : Subdivision specD :=
  .box (degrees 512 640) (degrees 640 768) (squareData yD304 yD318 yD306 yD319) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD258 : Subdivision specD :=
  .box (degrees 640 512) (degrees 768 640) (squareData yD317 yD325 yD318 yD326) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD259 : Subdivision specD :=
  .box (degrees 640 640) (degrees 768 768) (squareData yD318 yD326 yD319 yD327) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD260 : Subdivision specD :=
  .box (degrees 512 768) (degrees 640 896) (squareData yD306 yD319 yD307 yD320) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bD261 : Subdivision specD :=
  .box (degrees 768 512) (degrees 896 640) (squareData yD325 yD330 yD326 yD331) (by decide +kernel)
def treeD : Subdivision specD :=
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD0
  (.fork 1 bD1
  (.fork 0 bD2
  (.fork 0 bD3
  bD4))))
  (.fork 1 (.fork 0 bD5
  bD6)
  (.fork 1 (.fork 0 bD7
  bD8)
  (.fork 0 (.fork 0 bD9
  bD10)
  (.fork 1 bD11
  bD12)))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD13
  (.fork 0 bD14
  (.fork 1 bD15
  bD16)))
  (.fork 1 (.fork 0 bD17
  bD18)
  (.fork 0 bD19
  bD20)))
  (.fork 0 (.fork 1 (.fork 1 (.fork 0 bD21
  bD22)
  bD23)
  bD24)
  (.fork 1 (.fork 0 bD25
  bD26)
  (.fork 0 bD27
  bD28))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bD29
  bD30)
  (.fork 0 (.fork 1 bD31
  bD32)
  (.fork 1 bD33
  bD34)))
  (.fork 1 (.fork 0 bD35
  bD36)
  (.fork 0 (.fork 1 bD37
  bD38)
  (.fork 1 bD39
  bD40))))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD41
  bD42)
  (.fork 1 bD43
  bD44))
  (.fork 0 (.fork 1 (.fork 0 bD45
  bD46)
  (.fork 0 bD47
  bD48))
  (.fork 1 bD49
  bD50)))
  (.fork 1 (.fork 0 (.fork 1 bD51
  bD52)
  (.fork 1 bD53
  bD54))
  (.fork 0 (.fork 1 bD55
  bD56)
  (.fork 1 bD57
  bD58))))))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD59
  (.fork 0 bD60
  bD61))
  (.fork 1 (.fork 0 (.fork 1 bD62
  (.fork 0 bD63
  bD64))
  (.fork 1 bD65
  (.fork 0 bD66
  bD67)))
  (.fork 0 (.fork 1 (.fork 1 bD68
  bD69)
  bD70)
  (.fork 1 (.fork 0 bD71
  bD72)
  bD73))))
  (.fork 0 (.fork 1 (.fork 0 bD74
  (.fork 1 bD75
  bD76))
  (.fork 1 (.fork 0 bD77
  bD78)
  bD79))
  (.fork 1 (.fork 0 (.fork 1 bD80
  bD81)
  (.fork 1 bD82
  bD83))
  (.fork 0 (.fork 1 (.fork 0 bD84
  (.fork 1 bD85
  (.fork 1 bD86
  (.fork 0 bD87
  (.fork 1 bD88
  bD89)))))
  (.fork 1 (.fork 0 bD90
  (.fork 1 (.fork 0 bD91
  (.fork 1 bD92
  bD93))
  bD94))
  bD95))
  (.fork 1 (.fork 0 (.fork 1 bD96
  (.fork 1 bD97
  (.fork 0 (.fork 1 bD98
  bD99)
  bD100)))
  bD101)
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD102
  bD103)
  bD104)
  bD105)
  bD106)
  bD107))))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD108
  bD109)
  (.fork 1 bD110
  bD111))
  (.fork 0 (.fork 1 bD112
  (.fork 0 bD113
  bD114))
  (.fork 1 bD115
  (.fork 0 (.fork 1 bD116
  bD117)
  (.fork 1 bD118
  bD119)))))
  (.fork 1 (.fork 0 (.fork 1 bD120
  bD121)
  (.fork 1 bD122
  bD123))
  (.fork 0 (.fork 1 bD124
  bD125)
  bD126)))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD127
  bD128)
  (.fork 1 bD129
  bD130))
  (.fork 0 (.fork 1 bD131
  bD132)
  (.fork 1 bD133
  bD134)))
  (.fork 1 (.fork 0 (.fork 1 bD135
  bD136)
  bD137)
  (.fork 0 bD138
  bD139)))))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bD140
  bD141)
  (.fork 0 (.fork 1 bD142
  (.fork 1 bD143
  bD144))
  (.fork 1 bD145
  (.fork 0 bD146
  bD147))))
  (.fork 1 bD148
  (.fork 0 (.fork 1 bD149
  bD150)
  bD151)))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD152
  (.fork 1 bD153
  bD154))
  (.fork 1 bD155
  bD156))
  (.fork 1 (.fork 0 bD157
  bD158)
  (.fork 0 bD159
  bD160)))
  (.fork 1 (.fork 0 bD161
  bD162)
  (.fork 0 (.fork 1 bD163
  bD164)
  bD165)))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bD166
  bD167)
  (.fork 0 bD168
  bD169))
  (.fork 1 (.fork 0 bD170
  bD171)
  bD172))
  (.fork 0 (.fork 1 bD173
  bD174)
  (.fork 1 bD175
  bD176))))
  (.fork 1 (.fork 0 (.fork 1 bD177
  bD178)
  bD179)
  (.fork 1 (.fork 0 bD180
  bD181)
  (.fork 0 bD182
  bD183))))))
  (.fork 0 (.fork 1 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 (.fork 0 bD184
  bD185)
  (.fork 1 bD186
  bD187))
  (.fork 1 (.fork 0 (.fork 1 bD188
  bD189)
  (.fork 1 bD190
  bD191))
  (.fork 0 bD192
  bD193)))
  (.fork 1 (.fork 0 bD194
  bD195)
  (.fork 0 bD196
  bD197)))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bD198
  bD199)
  bD200)
  (.fork 1 bD201
  bD202))
  (.fork 0 (.fork 1 bD203
  bD204)
  (.fork 1 bD205
  bD206))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 bD207
  bD208)
  bD209)
  (.fork 1 bD210
  bD211))
  (.fork 0 (.fork 1 bD212
  bD213)
  bD214)))
  (.fork 1 (.fork 1 (.fork 0 bD215
  bD216)
  (.fork 0 bD217
  bD218))
  (.fork 1 (.fork 0 bD219
  bD220)
  (.fork 1 (.fork 0 bD221
  bD222)
  .discard))))
  (.fork 1 (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD223
  bD224)
  bD225)
  (.fork 0 (.fork 1 bD226
  bD227)
  bD228))
  (.fork 1 (.fork 0 bD229
  bD230)
  bD231))
  (.fork 0 (.fork 1 bD232
  bD233)
  (.fork 1 bD234
  bD235)))
  (.fork 1 (.fork 0 (.fork 1 bD236
  bD237)
  bD238)
  (.fork 1 bD239
  .discard)))))
  (.fork 1 (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD240
  (.fork 0 bD241
  bD242))
  (.fork 1 bD243
  bD244))
  (.fork 0 (.fork 1 (.fork 0 bD245
  bD246)
  (.fork 0 bD247
  bD248))
  (.fork 1 bD249
  bD250)))
  (.fork 1 (.fork 0 bD251
  (.fork 0 bD252
  bD253))
  (.fork 0 bD254
  (.fork 0 bD255
  .discard))))
  (.fork 0 (.fork 1 (.fork 0 (.fork 1 bD256
  bD257)
  (.fork 1 bD258
  bD259))
  (.fork 1 (.fork 0 bD260
  .discard)
  .discard))
  (.fork 1 (.fork 0 (.fork 1 bD261
  .discard)
  .discard)
  .discard))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem closedD : specD.RuledOut domainD :=
  proveDomain soundD treeD (by decide +kernel)

end MaxTerm513
