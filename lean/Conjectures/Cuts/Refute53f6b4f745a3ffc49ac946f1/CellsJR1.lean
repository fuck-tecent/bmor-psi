import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Boxes
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR2
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR3
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR4
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR5
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR6
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR7
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR8
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR9
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR10
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR11
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR12
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR13
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR14
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR15
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR16
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR17
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR18
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.PointsJR19

noncomputable section
namespace MaxTerm513
open Packed Box

set_option maxHeartbeats 5000000 in
def bJR0 : Subdivision specJR :=
  .box (multi 0 0 0 0) (multi 256 256 512 512) (cubeData (squareData yJR0 yJR221 yJR14 yJR239) (squareData yJR3 yJR224 yJR19 yJR245) (squareData yJR1 yJR222 yJR16 yJR241) (squareData yJR4 yJR225 yJR21 yJR247)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR1 : Subdivision specJR :=
  .box (multi 0 256 0 256) (multi 256 384 512 512) (cubeData (squareData yJR15 yJR240 yJR35 yJR266) (squareData yJR20 yJR246 yJR42 yJR273) (squareData yJR16 yJR241 yJR37 yJR268) (squareData yJR21 yJR247 yJR44 yJR275)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR2 : Subdivision specJR :=
  .box (multi 0 384 0 256) (multi 256 512 512 384) (cubeData (squareData yJR35 yJR266 yJR63 yJR297) (squareData yJR42 yJR273 yJR69 yJR303) (squareData yJR36 yJR267 yJR64 yJR298) (squareData yJR43 yJR274 yJR70 yJR304)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR3 : Subdivision specJR :=
  .box (multi 0 384 0 384) (multi 256 512 512 512) (cubeData (squareData yJR36 yJR267 yJR64 yJR298) (squareData yJR43 yJR274 yJR70 yJR304) (squareData yJR37 yJR268 yJR65 yJR299) (squareData yJR44 yJR275 yJR71 yJR305)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR4 : Subdivision specJR :=
  .box (multi 256 0 0 0) (multi 512 256 512 512) (cubeData (squareData yJR221 yJR671 yJR239 yJR713) (squareData yJR224 yJR677 yJR245 yJR725) (squareData yJR222 yJR672 yJR241 yJR715) (squareData yJR225 yJR678 yJR247 yJR727)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR5 : Subdivision specJR :=
  .box (multi 256 256 0 256) (multi 512 384 512 512) (cubeData (squareData yJR240 yJR714 yJR266 yJR762) (squareData yJR246 yJR726 yJR273 yJR774) (squareData yJR241 yJR715 yJR268 yJR763) (squareData yJR247 yJR727 yJR275 yJR775)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR6 : Subdivision specJR :=
  .box (multi 256 384 0 256) (multi 384 512 512 512) (cubeData (squareData yJR266 yJR464 yJR297 yJR492) (squareData yJR273 yJR470 yJR303 yJR498) (squareData yJR268 yJR465 yJR299 yJR493) (squareData yJR275 yJR472 yJR305 yJR500)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR7 : Subdivision specJR :=
  .box (multi 384 384 0 256) (multi 512 512 512 512) (cubeData (squareData yJR464 yJR762 yJR492 yJR806) (squareData yJR470 yJR774 yJR498 yJR818) (squareData yJR465 yJR763 yJR493 yJR807) (squareData yJR472 yJR775 yJR500 yJR819)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR8 : Subdivision specJR :=
  .box (multi 0 0 0 512) (multi 256 128 512 1024) (cubeData (squareData yJR1 yJR222 yJR8 yJR229) (squareData yJR4 yJR225 yJR10 yJR231) (squareData yJR2 yJR223 yJR9 yJR230) (squareData yJR5 yJR226 yJR11 yJR232)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR9 : Subdivision specJR :=
  .box (multi 0 128 0 512) (multi 256 256 512 1024) (cubeData (squareData yJR8 yJR229 yJR16 yJR241) (squareData yJR10 yJR231 yJR21 yJR247) (squareData yJR9 yJR230 yJR18 yJR244) (squareData yJR11 yJR232 yJR23 yJR250)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR10 : Subdivision specJR :=
  .box (multi 0 256 0 512) (multi 128 384 512 768) (cubeData (squareData yJR16 yJR137 yJR37 yJR155) (squareData yJR21 yJR140 yJR44 yJR160) (squareData yJR17 yJR138 yJR39 yJR156) (squareData yJR22 yJR141 yJR46 yJR162)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR11 : Subdivision specJR :=
  .box (multi 128 256 0 512) (multi 256 384 512 768) (cubeData (squareData yJR137 yJR241 yJR155 yJR268) (squareData yJR140 yJR247 yJR160 yJR275) (squareData yJR138 yJR242 yJR156 yJR270) (squareData yJR141 yJR248 yJR162 yJR277)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR12 : Subdivision specJR :=
  .box (multi 0 256 0 768) (multi 128 320 512 1024) (cubeData (squareData yJR17 yJR138 yJR29 yJR146) (squareData yJR22 yJR141 yJR32 yJR150) (squareData yJR18 yJR139 yJR31 yJR148) (squareData yJR23 yJR142 yJR34 yJR152)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR13 : Subdivision specJR :=
  .box (multi 128 256 0 768) (multi 256 320 512 1024) (cubeData (squareData yJR138 yJR242 yJR146 yJR257) (squareData yJR141 yJR248 yJR150 yJR261) (squareData yJR139 yJR244 yJR148 yJR259) (squareData yJR142 yJR250 yJR152 yJR263)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR14 : Subdivision specJR :=
  .box (multi 0 320 0 768) (multi 128 384 512 896) (cubeData (squareData yJR29 yJR146 yJR39 yJR156) (squareData yJR32 yJR150 yJR46 yJR162) (squareData yJR30 yJR147 yJR40 yJR157) (squareData yJR33 yJR151 yJR47 yJR163)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR15 : Subdivision specJR :=
  .box (multi 0 320 0 896) (multi 128 384 512 1024) (cubeData (squareData yJR30 yJR147 yJR40 yJR157) (squareData yJR33 yJR151 yJR47 yJR163) (squareData yJR31 yJR148 yJR41 yJR158) (squareData yJR34 yJR152 yJR48 yJR164)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR16 : Subdivision specJR :=
  .box (multi 128 320 0 768) (multi 256 384 512 896) (cubeData (squareData yJR146 yJR257 yJR156 yJR270) (squareData yJR150 yJR261 yJR162 yJR277) (squareData yJR147 yJR258 yJR157 yJR271) (squareData yJR151 yJR262 yJR163 yJR278)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR17 : Subdivision specJR :=
  .box (multi 128 320 0 896) (multi 256 384 512 1024) (cubeData (squareData yJR147 yJR258 yJR157 yJR271) (squareData yJR151 yJR262 yJR163 yJR278) (squareData yJR148 yJR259 yJR158 yJR272) (squareData yJR152 yJR263 yJR164 yJR279)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR18 : Subdivision specJR :=
  .box (multi 0 384 0 512) (multi 256 512 512 640) (cubeData (squareData yJR37 yJR268 yJR65 yJR299) (squareData yJR44 yJR275 yJR71 yJR305) (squareData yJR38 yJR269 yJR66 yJR300) (squareData yJR45 yJR276 yJR72 yJR306)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR19 : Subdivision specJR :=
  .box (multi 0 384 0 640) (multi 256 448 512 768) (cubeData (squareData yJR38 yJR269 yJR52 yJR285) (squareData yJR45 yJR276 yJR57 yJR290) (squareData yJR39 yJR270 yJR53 yJR286) (squareData yJR46 yJR277 yJR58 yJR291)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR20 : Subdivision specJR :=
  .box (multi 0 448 0 640) (multi 256 512 512 768) (cubeData (squareData yJR52 yJR285 yJR66 yJR300) (squareData yJR57 yJR290 yJR72 yJR306) (squareData yJR53 yJR286 yJR67 yJR301) (squareData yJR58 yJR291 yJR73 yJR307)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR21 : Subdivision specJR :=
  .box (multi 0 384 0 768) (multi 256 448 512 896) (cubeData (squareData yJR39 yJR270 yJR53 yJR286) (squareData yJR46 yJR277 yJR58 yJR291) (squareData yJR40 yJR271 yJR54 yJR287) (squareData yJR47 yJR278 yJR59 yJR292)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR22 : Subdivision specJR :=
  .box (multi 0 384 0 896) (multi 256 448 512 1024) (cubeData (squareData yJR40 yJR271 yJR54 yJR287) (squareData yJR47 yJR278 yJR59 yJR292) (squareData yJR41 yJR272 yJR55 yJR288) (squareData yJR48 yJR279 yJR60 yJR293)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR23 : Subdivision specJR :=
  .box (multi 0 448 0 768) (multi 256 512 512 1024) (cubeData (squareData yJR53 yJR286 yJR67 yJR301) (squareData yJR58 yJR291 yJR73 yJR307) (squareData yJR55 yJR288 yJR68 yJR302) (squareData yJR60 yJR293 yJR74 yJR309)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR24 : Subdivision specJR :=
  .box (multi 256 0 0 512) (multi 512 128 512 1024) (cubeData (squareData yJR222 yJR672 yJR229 yJR686) (squareData yJR225 yJR678 yJR231 yJR692) (squareData yJR223 yJR673 yJR230 yJR688) (squareData yJR226 yJR679 yJR232 yJR694)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR25 : Subdivision specJR :=
  .box (multi 256 128 0 512) (multi 384 256 512 1024) (cubeData (squareData yJR229 yJR412 yJR241 yJR427) (squareData yJR231 yJR415 yJR247 yJR435) (squareData yJR230 yJR414 yJR244 yJR430) (squareData yJR232 yJR417 yJR250 yJR438)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR26 : Subdivision specJR :=
  .box (multi 384 128 0 512) (multi 512 256 512 768) (cubeData (squareData yJR412 yJR686 yJR427 yJR715) (squareData yJR415 yJR692 yJR435 yJR727) (squareData yJR413 yJR687 yJR428 yJR716) (squareData yJR416 yJR693 yJR436 yJR728)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR27 : Subdivision specJR :=
  .box (multi 384 128 0 768) (multi 512 192 512 1024) (cubeData (squareData yJR413 yJR687 yJR420 yJR700) (squareData yJR416 yJR693 yJR423 yJR705) (squareData yJR414 yJR688 yJR421 yJR701) (squareData yJR417 yJR694 yJR424 yJR706)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR28 : Subdivision specJR :=
  .box (multi 384 192 0 768) (multi 512 256 512 1024) (cubeData (squareData yJR420 yJR700 yJR428 yJR716) (squareData yJR423 yJR705 yJR436 yJR728) (squareData yJR421 yJR701 yJR430 yJR718) (squareData yJR424 yJR706 yJR438 yJR730)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR29 : Subdivision specJR :=
  .box (multi 256 256 0 512) (multi 384 320 512 768) (cubeData (squareData yJR241 yJR427 yJR256 yJR447) (squareData yJR247 yJR435 yJR260 yJR453) (squareData yJR242 yJR428 yJR257 yJR448) (squareData yJR248 yJR436 yJR261 yJR455)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR30 : Subdivision specJR :=
  .box (multi 256 320 0 512) (multi 384 384 512 768) (cubeData (squareData yJR256 yJR447 yJR268 yJR465) (squareData yJR260 yJR453 yJR275 yJR472) (squareData yJR257 yJR448 yJR270 yJR467) (squareData yJR261 yJR455 yJR277 yJR474)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR31 : Subdivision specJR :=
  .box (multi 384 256 0 512) (multi 512 320 512 768) (cubeData (squareData yJR427 yJR715 yJR447 yJR743) (squareData yJR435 yJR727 yJR453 yJR750) (squareData yJR428 yJR716 yJR448 yJR744) (squareData yJR436 yJR728 yJR455 yJR751)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR32 : Subdivision specJR :=
  .box (multi 384 320 0 512) (multi 512 384 512 768) (cubeData (squareData yJR447 yJR743 yJR465 yJR763) (squareData yJR453 yJR750 yJR472 yJR775) (squareData yJR448 yJR744 yJR467 yJR765) (squareData yJR455 yJR751 yJR474 yJR777)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR33 : Subdivision specJR :=
  .box (multi 256 256 0 768) (multi 384 320 512 896) (cubeData (squareData yJR242 yJR428 yJR257 yJR448) (squareData yJR248 yJR436 yJR261 yJR455) (squareData yJR243 yJR429 yJR258 yJR449) (squareData yJR249 yJR437 yJR262 yJR456)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR34 : Subdivision specJR :=
  .box (multi 256 256 0 896) (multi 384 320 512 1024) (cubeData (squareData yJR243 yJR429 yJR258 yJR449) (squareData yJR249 yJR437 yJR262 yJR456) (squareData yJR244 yJR430 yJR259 yJR450) (squareData yJR250 yJR438 yJR263 yJR457)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR35 : Subdivision specJR :=
  .box (multi 256 320 0 768) (multi 384 384 512 896) (cubeData (squareData yJR257 yJR448 yJR270 yJR467) (squareData yJR261 yJR455 yJR277 yJR474) (squareData yJR258 yJR449 yJR271 yJR468) (squareData yJR262 yJR456 yJR278 yJR475)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR36 : Subdivision specJR :=
  .box (multi 256 320 0 896) (multi 384 384 512 1024) (cubeData (squareData yJR258 yJR449 yJR271 yJR468) (squareData yJR262 yJR456 yJR278 yJR475) (squareData yJR259 yJR450 yJR272 yJR469) (squareData yJR263 yJR457 yJR279 yJR476)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR37 : Subdivision specJR :=
  .box (multi 384 256 0 768) (multi 512 320 256 896) (cubeData (squareData yJR428 yJR716 yJR448 yJR744) (squareData yJR431 yJR722 yJR451 yJR747) (squareData yJR429 yJR717 yJR449 yJR745) (squareData yJR432 yJR723 yJR452 yJR748)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR38 : Subdivision specJR :=
  .box (multi 384 256 256 768) (multi 512 320 512 896) (cubeData (squareData yJR431 yJR722 yJR451 yJR747) (squareData yJR436 yJR728 yJR455 yJR751) (squareData yJR432 yJR723 yJR452 yJR748) (squareData yJR437 yJR729 yJR456 yJR752)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR39 : Subdivision specJR :=
  .box (multi 384 256 0 896) (multi 512 320 512 1024) (cubeData (squareData yJR429 yJR717 yJR449 yJR745) (squareData yJR437 yJR729 yJR456 yJR752) (squareData yJR430 yJR718 yJR450 yJR746) (squareData yJR438 yJR730 yJR457 yJR753)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR40 : Subdivision specJR :=
  .box (multi 384 320 0 768) (multi 512 384 512 896) (cubeData (squareData yJR448 yJR744 yJR467 yJR765) (squareData yJR455 yJR751 yJR474 yJR777) (squareData yJR449 yJR745 yJR468 yJR766) (squareData yJR456 yJR752 yJR475 yJR778)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR41 : Subdivision specJR :=
  .box (multi 384 320 0 896) (multi 512 384 512 1024) (cubeData (squareData yJR449 yJR745 yJR468 yJR766) (squareData yJR456 yJR752 yJR475 yJR778) (squareData yJR450 yJR746 yJR469 yJR767) (squareData yJR457 yJR753 yJR476 yJR779)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR42 : Subdivision specJR :=
  .box (multi 256 384 0 512) (multi 384 512 512 640) (cubeData (squareData yJR268 yJR465 yJR299 yJR493) (squareData yJR275 yJR472 yJR305 yJR500) (squareData yJR269 yJR466 yJR300 yJR494) (squareData yJR276 yJR473 yJR306 yJR501)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR43 : Subdivision specJR :=
  .box (multi 256 384 0 640) (multi 384 448 512 768) (cubeData (squareData yJR269 yJR466 yJR285 yJR482) (squareData yJR276 yJR473 yJR290 yJR486) (squareData yJR270 yJR467 yJR286 yJR483) (squareData yJR277 yJR474 yJR291 yJR487)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR44 : Subdivision specJR :=
  .box (multi 256 448 0 640) (multi 384 512 512 768) (cubeData (squareData yJR285 yJR482 yJR300 yJR494) (squareData yJR290 yJR486 yJR306 yJR501) (squareData yJR286 yJR483 yJR301 yJR495) (squareData yJR291 yJR487 yJR307 yJR502)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR45 : Subdivision specJR :=
  .box (multi 384 384 0 512) (multi 512 512 512 640) (cubeData (squareData yJR465 yJR763 yJR493 yJR807) (squareData yJR472 yJR775 yJR500 yJR819) (squareData yJR466 yJR764 yJR494 yJR808) (squareData yJR473 yJR776 yJR501 yJR820)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR46 : Subdivision specJR :=
  .box (multi 384 384 0 640) (multi 512 448 512 768) (cubeData (squareData yJR466 yJR764 yJR482 yJR790) (squareData yJR473 yJR776 yJR486 yJR796) (squareData yJR467 yJR765 yJR483 yJR791) (squareData yJR474 yJR777 yJR487 yJR797)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR47 : Subdivision specJR :=
  .box (multi 384 448 0 640) (multi 512 512 512 768) (cubeData (squareData yJR482 yJR790 yJR494 yJR808) (squareData yJR486 yJR796 yJR501 yJR820) (squareData yJR483 yJR791 yJR495 yJR809) (squareData yJR487 yJR797 yJR502 yJR821)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR48 : Subdivision specJR :=
  .box (multi 256 384 0 768) (multi 384 448 512 1024) (cubeData (squareData yJR270 yJR467 yJR286 yJR483) (squareData yJR277 yJR474 yJR291 yJR487) (squareData yJR272 yJR469 yJR288 yJR484) (squareData yJR279 yJR476 yJR293 yJR488)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR49 : Subdivision specJR :=
  .box (multi 256 448 0 768) (multi 384 512 512 1024) (cubeData (squareData yJR286 yJR483 yJR301 yJR495) (squareData yJR291 yJR487 yJR307 yJR502) (squareData yJR288 yJR484 yJR302 yJR497) (squareData yJR293 yJR488 yJR309 yJR504)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR50 : Subdivision specJR :=
  .box (multi 384 384 0 768) (multi 512 512 512 896) (cubeData (squareData yJR467 yJR765 yJR495 yJR809) (squareData yJR474 yJR777 yJR502 yJR821) (squareData yJR468 yJR766 yJR496 yJR810) (squareData yJR475 yJR778 yJR503 yJR822)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR51 : Subdivision specJR :=
  .box (multi 384 384 0 896) (multi 512 512 512 1024) (cubeData (squareData yJR468 yJR766 yJR496 yJR810) (squareData yJR475 yJR778 yJR503 yJR822) (squareData yJR469 yJR767 yJR497 yJR811) (squareData yJR476 yJR779 yJR504 yJR823)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR52 : Subdivision specJR :=
  .box (multi 0 0 512 0) (multi 256 256 1024 512) (cubeData (squareData yJR3 yJR224 yJR19 yJR245) (squareData yJR6 yJR227 yJR24 yJR251) (squareData yJR4 yJR225 yJR21 yJR247) (squareData yJR7 yJR228 yJR26 yJR253)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR53 : Subdivision specJR :=
  .box (multi 0 256 512 256) (multi 256 384 1024 512) (cubeData (squareData yJR20 yJR246 yJR42 yJR273) (squareData yJR25 yJR252 yJR49 yJR280) (squareData yJR21 yJR247 yJR44 yJR275) (squareData yJR26 yJR253 yJR50 yJR282)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR54 : Subdivision specJR :=
  .box (multi 0 384 512 256) (multi 128 512 1024 512) (cubeData (squareData yJR42 yJR159 yJR69 yJR175) (squareData yJR49 yJR165 yJR75 yJR180) (squareData yJR44 yJR160 yJR71 yJR176) (squareData yJR50 yJR166 yJR76 yJR181)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR55 : Subdivision specJR :=
  .box (multi 128 384 512 256) (multi 256 512 1024 512) (cubeData (squareData yJR159 yJR273 yJR175 yJR303) (squareData yJR165 yJR280 yJR180 yJR310) (squareData yJR160 yJR275 yJR176 yJR305) (squareData yJR166 yJR282 yJR181 yJR312)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR56 : Subdivision specJR :=
  .box (multi 256 0 512 0) (multi 384 256 1024 512) (cubeData (squareData yJR224 yJR406 yJR245 yJR433) (squareData yJR227 yJR409 yJR251 yJR442) (squareData yJR225 yJR407 yJR247 yJR435) (squareData yJR228 yJR410 yJR253 yJR444)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR57 : Subdivision specJR :=
  .box (multi 384 0 512 0) (multi 448 256 1024 512) (cubeData (squareData yJR406 yJR571 yJR433 yJR587) (squareData yJR409 yJR573 yJR442 yJR598) (squareData yJR407 yJR572 yJR435 yJR589) (squareData yJR410 yJR574 yJR444 yJR600)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR58 : Subdivision specJR :=
  .box (multi 448 0 512 0) (multi 512 256 1024 512) (cubeData (squareData yJR571 yJR677 yJR587 yJR725) (squareData yJR573 yJR683 yJR598 yJR738) (squareData yJR572 yJR678 yJR589 yJR727) (squareData yJR574 yJR684 yJR600 yJR740)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR59 : Subdivision specJR :=
  .box (multi 256 256 512 256) (multi 384 384 1024 512) (cubeData (squareData yJR246 yJR434 yJR273 yJR470) (squareData yJR252 yJR443 yJR280 yJR477) (squareData yJR247 yJR435 yJR275 yJR472) (squareData yJR253 yJR444 yJR282 yJR479)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR60 : Subdivision specJR :=
  .box (multi 256 384 512 384) (multi 384 512 1024 512) (cubeData (squareData yJR274 yJR471 yJR304 yJR499) (squareData yJR281 yJR478 yJR311 yJR506) (squareData yJR275 yJR472 yJR305 yJR500) (squareData yJR282 yJR479 yJR312 yJR507)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR61 : Subdivision specJR :=
  .box (multi 384 256 512 256) (multi 448 384 1024 512) (cubeData (squareData yJR434 yJR588 yJR470 yJR616) (squareData yJR443 yJR599 yJR477 yJR627) (squareData yJR435 yJR589 yJR472 yJR617) (squareData yJR444 yJR600 yJR479 yJR628)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR62 : Subdivision specJR :=
  .box (multi 448 256 512 256) (multi 512 384 1024 512) (cubeData (squareData yJR588 yJR726 yJR616 yJR774) (squareData yJR599 yJR739 yJR627 yJR786) (squareData yJR589 yJR727 yJR617 yJR775) (squareData yJR600 yJR740 yJR628 yJR787)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR63 : Subdivision specJR :=
  .box (multi 384 384 512 256) (multi 448 512 1024 512) (cubeData (squareData yJR470 yJR616 yJR498 yJR641) (squareData yJR477 yJR627 yJR505 yJR647) (squareData yJR472 yJR617 yJR500 yJR642) (squareData yJR479 yJR628 yJR507 yJR648)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR64 : Subdivision specJR :=
  .box (multi 448 384 512 256) (multi 512 512 1024 512) (cubeData (squareData yJR616 yJR774 yJR641 yJR818) (squareData yJR627 yJR786 yJR647 yJR829) (squareData yJR617 yJR775 yJR642 yJR819) (squareData yJR628 yJR787 yJR648 yJR830)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR65 : Subdivision specJR :=
  .box (multi 0 128 512 512) (multi 128 256 1024 1024) (cubeData (squareData yJR10 yJR133 yJR21 yJR140) (squareData yJR12 yJR135 yJR26 yJR143) (squareData yJR11 yJR134 yJR23 yJR142) (squareData yJR13 yJR136 yJR28 yJR145)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR66 : Subdivision specJR :=
  .box (multi 128 128 512 512) (multi 256 256 1024 1024) (cubeData (squareData yJR133 yJR231 yJR140 yJR247) (squareData yJR135 yJR233 yJR143 yJR253) (squareData yJR134 yJR232 yJR142 yJR250) (squareData yJR136 yJR234 yJR145 yJR255)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR67 : Subdivision specJR :=
  .box (multi 0 256 512 512) (multi 128 384 1024 768) (cubeData (squareData yJR21 yJR140 yJR44 yJR160) (squareData yJR26 yJR143 yJR50 yJR166) (squareData yJR22 yJR141 yJR46 yJR162) (squareData yJR27 yJR144 yJR51 yJR168)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR68 : Subdivision specJR :=
  .box (multi 128 256 512 512) (multi 256 320 1024 768) (cubeData (squareData yJR140 yJR247 yJR149 yJR260) (squareData yJR143 yJR253 yJR153 yJR264) (squareData yJR141 yJR248 yJR150 yJR261) (squareData yJR144 yJR254 yJR154 yJR265)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR69 : Subdivision specJR :=
  .box (multi 128 320 512 512) (multi 256 384 1024 768) (cubeData (squareData yJR149 yJR260 yJR160 yJR275) (squareData yJR153 yJR264 yJR166 yJR282) (squareData yJR150 yJR261 yJR162 yJR277) (squareData yJR154 yJR265 yJR168 yJR284)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR70 : Subdivision specJR :=
  .box (multi 0 384 512 512) (multi 128 448 1024 768) (cubeData (squareData yJR44 yJR160 yJR56 yJR169) (squareData yJR50 yJR166 yJR61 yJR172) (squareData yJR46 yJR162 yJR58 yJR171) (squareData yJR51 yJR168 yJR62 yJR174)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR71 : Subdivision specJR :=
  .box (multi 0 448 512 512) (multi 128 512 1024 768) (cubeData (squareData yJR56 yJR169 yJR71 yJR176) (squareData yJR61 yJR172 yJR76 yJR181) (squareData yJR58 yJR171 yJR73 yJR178) (squareData yJR62 yJR174 yJR78 yJR183)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR72 : Subdivision specJR :=
  .box (multi 128 384 512 512) (multi 256 448 1024 640) (cubeData (squareData yJR160 yJR275 yJR169 yJR289) (squareData yJR166 yJR282 yJR172 yJR294) (squareData yJR161 yJR276 yJR170 yJR290) (squareData yJR167 yJR283 yJR173 yJR295)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR73 : Subdivision specJR :=
  .box (multi 128 384 512 640) (multi 256 448 1024 768) (cubeData (squareData yJR161 yJR276 yJR170 yJR290) (squareData yJR167 yJR283 yJR173 yJR295) (squareData yJR162 yJR277 yJR171 yJR291) (squareData yJR168 yJR284 yJR174 yJR296)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR74 : Subdivision specJR :=
  .box (multi 128 448 512 512) (multi 256 512 1024 640) (cubeData (squareData yJR169 yJR289 yJR176 yJR305) (squareData yJR172 yJR294 yJR181 yJR312) (squareData yJR170 yJR290 yJR177 yJR306) (squareData yJR173 yJR295 yJR182 yJR313)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR75 : Subdivision specJR :=
  .box (multi 128 448 512 640) (multi 256 512 1024 768) (cubeData (squareData yJR170 yJR290 yJR177 yJR306) (squareData yJR173 yJR295 yJR182 yJR313) (squareData yJR171 yJR291 yJR178 yJR307) (squareData yJR174 yJR296 yJR183 yJR314)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR76 : Subdivision specJR :=
  .box (multi 256 192 512 512) (multi 384 256 1024 768) (cubeData (squareData yJR235 yJR422 yJR247 yJR435) (squareData yJR237 yJR425 yJR253 yJR444) (squareData yJR236 yJR423 yJR248 yJR436) (squareData yJR238 yJR426 yJR254 yJR446)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR77 : Subdivision specJR :=
  .box (multi 384 0 512 512) (multi 512 128 1024 1024) (cubeData (squareData yJR407 yJR678 yJR415 yJR692) (squareData yJR410 yJR684 yJR418 yJR698) (squareData yJR408 yJR679 yJR417 yJR694) (squareData yJR411 yJR685 yJR419 yJR699)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR78 : Subdivision specJR :=
  .box (multi 448 128 512 512) (multi 512 192 1024 1024) (cubeData (squareData yJR575 yJR692 yJR579 yJR704) (squareData yJR577 yJR698 yJR584 yJR710) (squareData yJR576 yJR694 yJR581 yJR706) (squareData yJR578 yJR699 yJR586 yJR712)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR79 : Subdivision specJR :=
  .box (multi 384 192 512 512) (multi 448 256 1024 768) (cubeData (squareData yJR422 yJR579 yJR435 yJR589) (squareData yJR425 yJR584 yJR444 yJR600) (squareData yJR423 yJR580 yJR436 yJR590) (squareData yJR426 yJR585 yJR446 yJR602)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR80 : Subdivision specJR :=
  .box (multi 448 192 512 512) (multi 512 256 1024 768) (cubeData (squareData yJR579 yJR704 yJR589 yJR727) (squareData yJR584 yJR710 yJR600 yJR740) (squareData yJR580 yJR705 yJR590 yJR728) (squareData yJR585 yJR711 yJR602 yJR742)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR81 : Subdivision specJR :=
  .box (multi 448 192 512 768) (multi 512 256 768 1024) (cubeData (squareData yJR580 yJR705 yJR590 yJR728) (squareData yJR582 yJR708 yJR595 yJR735) (squareData yJR581 yJR706 yJR592 yJR730) (squareData yJR583 yJR709 yJR597 yJR737)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR82 : Subdivision specJR :=
  .box (multi 256 256 512 512) (multi 320 320 1024 768) (cubeData (squareData yJR247 yJR384 yJR260 yJR388) (squareData yJR253 yJR386 yJR264 yJR391) (squareData yJR248 yJR385 yJR261 yJR390) (squareData yJR254 yJR387 yJR265 yJR393)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR83 : Subdivision specJR :=
  .box (multi 256 320 512 512) (multi 320 384 1024 768) (cubeData (squareData yJR260 yJR388 yJR275 yJR394) (squareData yJR264 yJR391 yJR282 yJR397) (squareData yJR261 yJR390 yJR277 yJR396) (squareData yJR265 yJR393 yJR284 yJR399)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR84 : Subdivision specJR :=
  .box (multi 320 256 512 512) (multi 384 320 1024 768) (cubeData (squareData yJR384 yJR435 yJR388 yJR453) (squareData yJR386 yJR444 yJR391 yJR461) (squareData yJR385 yJR436 yJR390 yJR455) (squareData yJR387 yJR446 yJR393 yJR463)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR85 : Subdivision specJR :=
  .box (multi 320 320 512 512) (multi 384 384 1024 640) (cubeData (squareData yJR388 yJR453 yJR394 yJR472) (squareData yJR391 yJR461 yJR397 yJR479) (squareData yJR389 yJR454 yJR395 yJR473) (squareData yJR392 yJR462 yJR398 yJR480)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR86 : Subdivision specJR :=
  .box (multi 256 384 512 512) (multi 320 448 1024 640) (cubeData (squareData yJR275 yJR394 yJR289 yJR400) (squareData yJR282 yJR397 yJR294 yJR403) (squareData yJR276 yJR395 yJR290 yJR401) (squareData yJR283 yJR398 yJR295 yJR404)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR87 : Subdivision specJR :=
  .box (multi 320 384 512 512) (multi 384 448 1024 640) (cubeData (squareData yJR394 yJR472 yJR400 yJR485) (squareData yJR397 yJR479 yJR403 yJR489) (squareData yJR395 yJR473 yJR401 yJR486) (squareData yJR398 yJR480 yJR404 yJR490)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR88 : Subdivision specJR :=
  .box (multi 256 448 512 512) (multi 384 512 1024 640) (cubeData (squareData yJR289 yJR485 yJR305 yJR500) (squareData yJR294 yJR489 yJR312 yJR507) (squareData yJR290 yJR486 yJR306 yJR501) (squareData yJR295 yJR490 yJR313 yJR508)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR89 : Subdivision specJR :=
  .box (multi 256 384 512 640) (multi 320 448 1024 768) (cubeData (squareData yJR276 yJR395 yJR290 yJR401) (squareData yJR283 yJR398 yJR295 yJR404) (squareData yJR277 yJR396 yJR291 yJR402) (squareData yJR284 yJR399 yJR296 yJR405)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR90 : Subdivision specJR :=
  .box (multi 320 384 512 640) (multi 384 448 1024 768) (cubeData (squareData yJR395 yJR473 yJR401 yJR486) (squareData yJR398 yJR480 yJR404 yJR490) (squareData yJR396 yJR474 yJR402 yJR487) (squareData yJR399 yJR481 yJR405 yJR491)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR91 : Subdivision specJR :=
  .box (multi 256 448 512 640) (multi 384 512 1024 768) (cubeData (squareData yJR290 yJR486 yJR306 yJR501) (squareData yJR295 yJR490 yJR313 yJR508) (squareData yJR291 yJR487 yJR307 yJR502) (squareData yJR296 yJR491 yJR314 yJR509)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR92 : Subdivision specJR :=
  .box (multi 384 256 512 512) (multi 448 320 768 768) (cubeData (squareData yJR435 yJR589 yJR453 yJR603) (squareData yJR439 yJR593 yJR458 yJR608) (squareData yJR436 yJR590 yJR455 yJR605) (squareData yJR441 yJR595 yJR460 yJR610)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR93 : Subdivision specJR :=
  .box (multi 384 256 768 512) (multi 448 320 1024 640) (cubeData (squareData yJR439 yJR593 yJR458 yJR608) (squareData yJR444 yJR600 yJR461 yJR613) (squareData yJR440 yJR594 yJR459 yJR609) (squareData yJR445 yJR601 yJR462 yJR614)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR94 : Subdivision specJR :=
  .box (multi 384 256 768 640) (multi 448 320 1024 768) (cubeData (squareData yJR440 yJR594 yJR459 yJR609) (squareData yJR445 yJR601 yJR462 yJR614) (squareData yJR441 yJR595 yJR460 yJR610) (squareData yJR446 yJR602 yJR463 yJR615)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR95 : Subdivision specJR :=
  .box (multi 384 320 512 512) (multi 448 384 1024 640) (cubeData (squareData yJR453 yJR603 yJR472 yJR617) (squareData yJR461 yJR613 yJR479 yJR628) (squareData yJR454 yJR604 yJR473 yJR618) (squareData yJR462 yJR614 yJR480 yJR629)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR96 : Subdivision specJR :=
  .box (multi 448 256 512 512) (multi 512 320 768 768) (cubeData (squareData yJR589 yJR727 yJR603 yJR750) (squareData yJR593 yJR733 yJR608 yJR754) (squareData yJR590 yJR728 yJR605 yJR751) (squareData yJR595 yJR735 yJR610 yJR756)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR97 : Subdivision specJR :=
  .box (multi 448 256 768 512) (multi 512 320 1024 640) (cubeData (squareData yJR593 yJR733 yJR608 yJR754) (squareData yJR600 yJR740 yJR613 yJR759) (squareData yJR594 yJR734 yJR609 yJR755) (squareData yJR601 yJR741 yJR614 yJR760)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR98 : Subdivision specJR :=
  .box (multi 448 320 512 512) (multi 512 384 768 768) (cubeData (squareData yJR603 yJR750 yJR617 yJR775) (squareData yJR608 yJR754 yJR622 yJR781) (squareData yJR605 yJR751 yJR619 yJR777) (squareData yJR610 yJR756 yJR624 yJR783)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR99 : Subdivision specJR :=
  .box (multi 448 320 768 512) (multi 512 384 1024 640) (cubeData (squareData yJR608 yJR754 yJR622 yJR781) (squareData yJR613 yJR759 yJR628 yJR787) (squareData yJR609 yJR755 yJR623 yJR782) (squareData yJR614 yJR760 yJR629 yJR788)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR100 : Subdivision specJR :=
  .box (multi 448 256 512 768) (multi 512 320 768 896) (cubeData (squareData yJR590 yJR728 yJR605 yJR751) (squareData yJR595 yJR735 yJR610 yJR756) (squareData yJR591 yJR729 yJR606 yJR752) (squareData yJR596 yJR736 yJR611 yJR757)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR101 : Subdivision specJR :=
  .box (multi 448 256 512 896) (multi 512 320 768 1024) (cubeData (squareData yJR591 yJR729 yJR606 yJR752) (squareData yJR596 yJR736 yJR611 yJR757) (squareData yJR592 yJR730 yJR607 yJR753) (squareData yJR597 yJR737 yJR612 yJR758)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR102 : Subdivision specJR :=
  .box (multi 448 320 512 768) (multi 512 384 768 896) (cubeData (squareData yJR605 yJR751 yJR619 yJR777) (squareData yJR610 yJR756 yJR624 yJR783) (squareData yJR606 yJR752 yJR620 yJR778) (squareData yJR611 yJR757 yJR625 yJR784)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR103 : Subdivision specJR :=
  .box (multi 448 320 512 896) (multi 512 384 768 1024) (cubeData (squareData yJR606 yJR752 yJR620 yJR778) (squareData yJR611 yJR757 yJR625 yJR784) (squareData yJR607 yJR753 yJR621 yJR779) (squareData yJR612 yJR758 yJR626 yJR785)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR104 : Subdivision specJR :=
  .box (multi 384 384 512 512) (multi 448 512 1024 640) (cubeData (squareData yJR472 yJR617 yJR500 yJR642) (squareData yJR479 yJR628 yJR507 yJR648) (squareData yJR473 yJR618 yJR501 yJR643) (squareData yJR480 yJR629 yJR508 yJR649)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR105 : Subdivision specJR :=
  .box (multi 384 384 512 640) (multi 448 448 1024 768) (cubeData (squareData yJR473 yJR618 yJR486 yJR631) (squareData yJR480 yJR629 yJR490 yJR637) (squareData yJR474 yJR619 yJR487 yJR632) (squareData yJR481 yJR630 yJR491 yJR638)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR106 : Subdivision specJR :=
  .box (multi 384 448 512 640) (multi 448 512 1024 768) (cubeData (squareData yJR486 yJR631 yJR501 yJR643) (squareData yJR490 yJR637 yJR508 yJR649) (squareData yJR487 yJR632 yJR502 yJR644) (squareData yJR491 yJR638 yJR509 yJR650)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR107 : Subdivision specJR :=
  .box (multi 448 384 512 512) (multi 512 512 1024 640) (cubeData (squareData yJR617 yJR775 yJR642 yJR819) (squareData yJR628 yJR787 yJR648 yJR830) (squareData yJR618 yJR776 yJR643 yJR820) (squareData yJR629 yJR788 yJR649 yJR831)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR108 : Subdivision specJR :=
  .box (multi 448 384 512 640) (multi 512 448 1024 768) (cubeData (squareData yJR618 yJR776 yJR631 yJR796) (squareData yJR629 yJR788 yJR637 yJR802) (squareData yJR619 yJR777 yJR632 yJR797) (squareData yJR630 yJR789 yJR638 yJR803)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR109 : Subdivision specJR :=
  .box (multi 448 448 512 640) (multi 512 512 1024 768) (cubeData (squareData yJR631 yJR796 yJR643 yJR820) (squareData yJR637 yJR802 yJR649 yJR831) (squareData yJR632 yJR797 yJR644 yJR821) (squareData yJR638 yJR803 yJR650 yJR832)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR110 : Subdivision specJR :=
  .box (multi 448 384 512 768) (multi 512 448 768 1024) (cubeData (squareData yJR619 yJR777 yJR632 yJR797) (squareData yJR624 yJR783 yJR635 yJR800) (squareData yJR621 yJR779 yJR634 yJR799) (squareData yJR626 yJR785 yJR636 yJR801)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR111 : Subdivision specJR :=
  .box (multi 448 448 512 768) (multi 512 512 1024 896) (cubeData (squareData yJR632 yJR797 yJR644 yJR821) (squareData yJR638 yJR803 yJR650 yJR832) (squareData yJR633 yJR798 yJR645 yJR822) (squareData yJR639 yJR804 yJR651 yJR833)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR112 : Subdivision specJR :=
  .box (multi 448 448 512 896) (multi 512 512 1024 1024) (cubeData (squareData yJR633 yJR798 yJR645 yJR822) (squareData yJR639 yJR804 yJR651 yJR833) (squareData yJR634 yJR799 yJR646 yJR823) (squareData yJR640 yJR805 yJR652 yJR834)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR113 : Subdivision specJR :=
  .box (multi 0 512 0 512) (multi 256 640 512 640) (cubeData (squareData yJR65 yJR299 yJR80 yJR317) (squareData yJR71 yJR305 yJR84 yJR322) (squareData yJR66 yJR300 yJR81 yJR318) (squareData yJR72 yJR306 yJR85 yJR323)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR114 : Subdivision specJR :=
  .box (multi 0 512 0 640) (multi 256 640 512 768) (cubeData (squareData yJR66 yJR300 yJR81 yJR318) (squareData yJR72 yJR306 yJR85 yJR323) (squareData yJR67 yJR301 yJR82 yJR319) (squareData yJR73 yJR307 yJR86 yJR324)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR115 : Subdivision specJR :=
  .box (multi 0 640 0 512) (multi 256 768 512 768) (cubeData (squareData yJR80 yJR317 yJR92 yJR338) (squareData yJR84 yJR322 yJR95 yJR342) (squareData yJR82 yJR319 yJR93 yJR339) (squareData yJR86 yJR324 yJR96 yJR344)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR116 : Subdivision specJR :=
  .box (multi 0 512 0 768) (multi 256 640 512 1024) (cubeData (squareData yJR67 yJR301 yJR82 yJR319) (squareData yJR73 yJR307 yJR86 yJR324) (squareData yJR68 yJR302 yJR83 yJR321) (squareData yJR74 yJR309 yJR87 yJR326)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR117 : Subdivision specJR :=
  .box (multi 0 640 0 768) (multi 128 768 512 1024) (cubeData (squareData yJR82 yJR185 yJR93 yJR197) (squareData yJR86 yJR189 yJR96 yJR199) (squareData yJR83 yJR186 yJR94 yJR198) (squareData yJR87 yJR191 yJR97 yJR201)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR118 : Subdivision specJR :=
  .box (multi 128 640 0 768) (multi 256 768 512 1024) (cubeData (squareData yJR185 yJR319 yJR197 yJR339) (squareData yJR189 yJR324 yJR199 yJR344) (squareData yJR186 yJR321 yJR198 yJR341) (squareData yJR191 yJR326 yJR201 yJR346)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR119 : Subdivision specJR :=
  .box (multi 0 768 0 768) (multi 256 832 512 1024) (cubeData (squareData yJR93 yJR339 yJR101 yJR352) (squareData yJR96 yJR344 yJR103 yJR354) (squareData yJR94 yJR341 yJR102 yJR353) (squareData yJR97 yJR346 yJR104 yJR355)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR120 : Subdivision specJR :=
  .box (multi 0 832 0 768) (multi 256 896 512 1024) (cubeData (squareData yJR101 yJR352 yJR107 yJR358) (squareData yJR103 yJR354 yJR110 yJR361) (squareData yJR102 yJR353 yJR109 yJR360) (squareData yJR104 yJR355 yJR112 yJR363)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR121 : Subdivision specJR :=
  .box (multi 0 896 0 896) (multi 256 960 512 1024) (cubeData (squareData yJR108 yJR359 yJR116 yJR367) (squareData yJR111 yJR362 yJR119 yJR370) (squareData yJR109 yJR360 yJR118 yJR369) (squareData yJR112 yJR363 yJR121 yJR372)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR122 : Subdivision specJR :=
  .box (multi 0 960 0 896) (multi 256 1024 512 960) (cubeData (squareData yJR116 yJR367 yJR125 yJR376) (squareData yJR119 yJR370 yJR128 yJR379) (squareData yJR117 yJR368 yJR126 yJR377) (squareData yJR120 yJR371 yJR129 yJR380)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR123 : Subdivision specJR :=
  .box (multi 0 960 0 960) (multi 256 1024 512 1024) (cubeData (squareData yJR117 yJR368 yJR126 yJR377) (squareData yJR120 yJR371 yJR129 yJR380) (squareData yJR118 yJR369 yJR127 yJR378) (squareData yJR121 yJR372 yJR130 yJR381)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR124 : Subdivision specJR :=
  .box (multi 256 512 0 512) (multi 384 640 512 640) (cubeData (squareData yJR299 yJR493 yJR317 yJR512) (squareData yJR305 yJR500 yJR322 yJR517) (squareData yJR300 yJR494 yJR318 yJR513) (squareData yJR306 yJR501 yJR323 yJR518)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR125 : Subdivision specJR :=
  .box (multi 256 512 0 640) (multi 384 640 512 768) (cubeData (squareData yJR300 yJR494 yJR318 yJR513) (squareData yJR306 yJR501 yJR323 yJR518) (squareData yJR301 yJR495 yJR319 yJR514) (squareData yJR307 yJR502 yJR324 yJR519)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR126 : Subdivision specJR :=
  .box (multi 384 512 0 512) (multi 512 640 512 640) (cubeData (squareData yJR493 yJR807 yJR512 yJR839) (squareData yJR500 yJR819 yJR517 yJR847) (squareData yJR494 yJR808 yJR513 yJR840) (squareData yJR501 yJR820 yJR518 yJR848)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR127 : Subdivision specJR :=
  .box (multi 384 512 0 640) (multi 512 640 512 768) (cubeData (squareData yJR494 yJR808 yJR513 yJR840) (squareData yJR501 yJR820 yJR518 yJR848) (squareData yJR495 yJR809 yJR514 yJR841) (squareData yJR502 yJR821 yJR519 yJR849)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR128 : Subdivision specJR :=
  .box (multi 256 640 0 512) (multi 384 768 512 768) (cubeData (squareData yJR317 yJR512 yJR338 yJR533) (squareData yJR322 yJR517 yJR342 yJR538) (squareData yJR319 yJR514 yJR339 yJR535) (squareData yJR324 yJR519 yJR344 yJR540)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR129 : Subdivision specJR :=
  .box (multi 384 640 0 512) (multi 512 768 512 640) (cubeData (squareData yJR512 yJR839 yJR533 yJR867) (squareData yJR517 yJR847 yJR538 yJR874) (squareData yJR513 yJR840 yJR534 yJR868) (squareData yJR518 yJR848 yJR539 yJR875)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR130 : Subdivision specJR :=
  .box (multi 384 640 0 640) (multi 512 768 512 768) (cubeData (squareData yJR513 yJR840 yJR534 yJR868) (squareData yJR518 yJR848 yJR539 yJR875) (squareData yJR514 yJR841 yJR535 yJR869) (squareData yJR519 yJR849 yJR540 yJR876)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR131 : Subdivision specJR :=
  .box (multi 256 512 0 768) (multi 384 640 512 1024) (cubeData (squareData yJR301 yJR495 yJR319 yJR514) (squareData yJR307 yJR502 yJR324 yJR519) (squareData yJR302 yJR497 yJR321 yJR516) (squareData yJR309 yJR504 yJR326 yJR521)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR132 : Subdivision specJR :=
  .box (multi 384 512 0 768) (multi 512 640 512 1024) (cubeData (squareData yJR495 yJR809 yJR514 yJR841) (squareData yJR502 yJR821 yJR519 yJR849) (squareData yJR497 yJR811 yJR516 yJR843) (squareData yJR504 yJR823 yJR521 yJR851)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR133 : Subdivision specJR :=
  .box (multi 256 640 0 768) (multi 384 768 512 896) (cubeData (squareData yJR319 yJR514 yJR339 yJR535) (squareData yJR324 yJR519 yJR344 yJR540) (squareData yJR320 yJR515 yJR340 yJR536) (squareData yJR325 yJR520 yJR345 yJR541)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR134 : Subdivision specJR :=
  .box (multi 256 640 0 896) (multi 384 768 512 1024) (cubeData (squareData yJR320 yJR515 yJR340 yJR536) (squareData yJR325 yJR520 yJR345 yJR541) (squareData yJR321 yJR516 yJR341 yJR537) (squareData yJR326 yJR521 yJR346 yJR542)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR135 : Subdivision specJR :=
  .box (multi 384 640 0 768) (multi 512 768 512 896) (cubeData (squareData yJR514 yJR841 yJR535 yJR869) (squareData yJR519 yJR849 yJR540 yJR876) (squareData yJR515 yJR842 yJR536 yJR870) (squareData yJR520 yJR850 yJR541 yJR877)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR136 : Subdivision specJR :=
  .box (multi 384 640 0 896) (multi 512 768 512 1024) (cubeData (squareData yJR515 yJR842 yJR536 yJR870) (squareData yJR520 yJR850 yJR541 yJR877) (squareData yJR516 yJR843 yJR537 yJR871) (squareData yJR521 yJR851 yJR542 yJR878)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR137 : Subdivision specJR :=
  .box (multi 256 768 0 768) (multi 384 832 512 1024) (cubeData (squareData yJR339 yJR535 yJR352 yJR548) (squareData yJR344 yJR540 yJR354 yJR550) (squareData yJR341 yJR537 yJR353 yJR549) (squareData yJR346 yJR542 yJR355 yJR551)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR138 : Subdivision specJR :=
  .box (multi 256 832 0 768) (multi 384 896 512 1024) (cubeData (squareData yJR352 yJR548 yJR358 yJR554) (squareData yJR354 yJR550 yJR361 yJR557) (squareData yJR353 yJR549 yJR360 yJR556) (squareData yJR355 yJR551 yJR363 yJR559)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR139 : Subdivision specJR :=
  .box (multi 384 768 0 768) (multi 512 896 512 896) (cubeData (squareData yJR535 yJR869 yJR554 yJR888) (squareData yJR540 yJR876 yJR557 yJR891) (squareData yJR536 yJR870 yJR555 yJR889) (squareData yJR541 yJR877 yJR558 yJR892)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR140 : Subdivision specJR :=
  .box (multi 384 768 0 896) (multi 512 896 512 1024) (cubeData (squareData yJR536 yJR870 yJR555 yJR889) (squareData yJR541 yJR877 yJR558 yJR892) (squareData yJR537 yJR871 yJR556 yJR890) (squareData yJR542 yJR878 yJR559 yJR893)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR141 : Subdivision specJR :=
  .box (multi 256 896 0 896) (multi 512 960 512 1024) (cubeData (squareData yJR359 yJR889 yJR367 yJR897) (squareData yJR362 yJR892 yJR370 yJR899) (squareData yJR360 yJR890 yJR369 yJR898) (squareData yJR363 yJR893 yJR372 yJR900)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR142 : Subdivision specJR :=
  .box (multi 0 512 512 512) (multi 128 640 1024 640) (cubeData (squareData yJR71 yJR176 yJR84 yJR187) (squareData yJR76 yJR181 yJR88 yJR192) (squareData yJR72 yJR177 yJR85 yJR188) (squareData yJR77 yJR182 yJR89 yJR193)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR143 : Subdivision specJR :=
  .box (multi 0 512 512 640) (multi 128 640 1024 768) (cubeData (squareData yJR72 yJR177 yJR85 yJR188) (squareData yJR77 yJR182 yJR89 yJR193) (squareData yJR73 yJR178 yJR86 yJR189) (squareData yJR78 yJR183 yJR90 yJR194)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR144 : Subdivision specJR :=
  .box (multi 128 512 512 512) (multi 256 640 1024 640) (cubeData (squareData yJR176 yJR305 yJR187 yJR322) (squareData yJR181 yJR312 yJR192 yJR327) (squareData yJR177 yJR306 yJR188 yJR323) (squareData yJR182 yJR313 yJR193 yJR328)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR145 : Subdivision specJR :=
  .box (multi 128 512 512 640) (multi 256 640 1024 768) (cubeData (squareData yJR177 yJR306 yJR188 yJR323) (squareData yJR182 yJR313 yJR193 yJR328) (squareData yJR178 yJR307 yJR189 yJR324) (squareData yJR183 yJR314 yJR194 yJR329)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR146 : Subdivision specJR :=
  .box (multi 0 640 512 512) (multi 256 768 1024 768) (cubeData (squareData yJR84 yJR322 yJR95 yJR342) (squareData yJR88 yJR327 yJR98 yJR347) (squareData yJR86 yJR324 yJR96 yJR344) (squareData yJR90 yJR329 yJR99 yJR349)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR147 : Subdivision specJR :=
  .box (multi 0 512 512 768) (multi 128 640 1024 1024) (cubeData (squareData yJR73 yJR178 yJR86 yJR189) (squareData yJR78 yJR183 yJR90 yJR194) (squareData yJR74 yJR179 yJR87 yJR191) (squareData yJR79 yJR184 yJR91 yJR196)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR148 : Subdivision specJR :=
  .box (multi 128 512 512 768) (multi 256 640 1024 1024) (cubeData (squareData yJR178 yJR307 yJR189 yJR324) (squareData yJR183 yJR314 yJR194 yJR329) (squareData yJR179 yJR309 yJR191 yJR326) (squareData yJR184 yJR316 yJR196 yJR331)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR149 : Subdivision specJR :=
  .box (multi 0 640 512 768) (multi 128 768 1024 1024) (cubeData (squareData yJR86 yJR189 yJR96 yJR199) (squareData yJR90 yJR194 yJR99 yJR202) (squareData yJR87 yJR191 yJR97 yJR201) (squareData yJR91 yJR196 yJR100 yJR204)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR150 : Subdivision specJR :=
  .box (multi 128 640 512 768) (multi 256 768 1024 896) (cubeData (squareData yJR189 yJR324 yJR199 yJR344) (squareData yJR194 yJR329 yJR202 yJR349) (squareData yJR190 yJR325 yJR200 yJR345) (squareData yJR195 yJR330 yJR203 yJR350)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR151 : Subdivision specJR :=
  .box (multi 0 768 512 768) (multi 128 832 1024 1024) (cubeData (squareData yJR96 yJR199 yJR103 yJR205) (squareData yJR99 yJR202 yJR105 yJR207) (squareData yJR97 yJR201 yJR104 yJR206) (squareData yJR100 yJR204 yJR106 yJR208)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR152 : Subdivision specJR :=
  .box (multi 0 832 512 768) (multi 128 896 1024 1024) (cubeData (squareData yJR103 yJR205 yJR110 yJR209) (squareData yJR105 yJR207 yJR113 yJR211) (squareData yJR104 yJR206 yJR112 yJR210) (squareData yJR106 yJR208 yJR115 yJR212)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR153 : Subdivision specJR :=
  .box (multi 128 768 512 768) (multi 256 832 1024 1024) (cubeData (squareData yJR199 yJR344 yJR205 yJR354) (squareData yJR202 yJR349 yJR207 yJR356) (squareData yJR201 yJR346 yJR206 yJR355) (squareData yJR204 yJR351 yJR208 yJR357)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR154 : Subdivision specJR :=
  .box (multi 128 832 512 768) (multi 256 896 1024 1024) (cubeData (squareData yJR205 yJR354 yJR209 yJR361) (squareData yJR207 yJR356 yJR211 yJR364) (squareData yJR206 yJR355 yJR210 yJR363) (squareData yJR208 yJR357 yJR212 yJR366)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR155 : Subdivision specJR :=
  .box (multi 0 896 512 896) (multi 256 960 1024 1024) (cubeData (squareData yJR111 yJR362 yJR119 yJR370) (squareData yJR114 yJR365 yJR122 yJR373) (squareData yJR112 yJR363 yJR121 yJR372) (squareData yJR115 yJR366 yJR124 yJR375)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR156 : Subdivision specJR :=
  .box (multi 0 960 512 960) (multi 128 1024 1024 1024) (cubeData (squareData yJR120 yJR213 yJR129 yJR217) (squareData yJR123 yJR215 yJR131 yJR219) (squareData yJR121 yJR214 yJR130 yJR218) (squareData yJR124 yJR216 yJR132 yJR220)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR157 : Subdivision specJR :=
  .box (multi 128 960 512 960) (multi 256 1024 1024 1024) (cubeData (squareData yJR213 yJR371 yJR217 yJR380) (squareData yJR215 yJR374 yJR219 yJR382) (squareData yJR214 yJR372 yJR218 yJR381) (squareData yJR216 yJR375 yJR220 yJR383)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR158 : Subdivision specJR :=
  .box (multi 256 512 512 512) (multi 384 640 1024 640) (cubeData (squareData yJR305 yJR500 yJR322 yJR517) (squareData yJR312 yJR507 yJR327 yJR522) (squareData yJR306 yJR501 yJR323 yJR518) (squareData yJR313 yJR508 yJR328 yJR523)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR159 : Subdivision specJR :=
  .box (multi 256 512 512 640) (multi 384 640 1024 768) (cubeData (squareData yJR306 yJR501 yJR323 yJR518) (squareData yJR313 yJR508 yJR328 yJR523) (squareData yJR307 yJR502 yJR324 yJR519) (squareData yJR314 yJR509 yJR329 yJR524)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR160 : Subdivision specJR :=
  .box (multi 256 640 512 512) (multi 384 768 1024 640) (cubeData (squareData yJR322 yJR517 yJR342 yJR538) (squareData yJR327 yJR522 yJR347 yJR543) (squareData yJR323 yJR518 yJR343 yJR539) (squareData yJR328 yJR523 yJR348 yJR544)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR161 : Subdivision specJR :=
  .box (multi 256 640 512 640) (multi 384 768 1024 768) (cubeData (squareData yJR323 yJR518 yJR343 yJR539) (squareData yJR328 yJR523 yJR348 yJR544) (squareData yJR324 yJR519 yJR344 yJR540) (squareData yJR329 yJR524 yJR349 yJR545)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR162 : Subdivision specJR :=
  .box (multi 384 512 512 512) (multi 448 640 1024 640) (cubeData (squareData yJR500 yJR642 yJR517 yJR657) (squareData yJR507 yJR648 yJR522 yJR662) (squareData yJR501 yJR643 yJR518 yJR658) (squareData yJR508 yJR649 yJR523 yJR663)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR163 : Subdivision specJR :=
  .box (multi 384 512 512 640) (multi 448 640 1024 768) (cubeData (squareData yJR501 yJR643 yJR518 yJR658) (squareData yJR508 yJR649 yJR523 yJR663) (squareData yJR502 yJR644 yJR519 yJR659) (squareData yJR509 yJR650 yJR524 yJR664)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR164 : Subdivision specJR :=
  .box (multi 448 512 512 512) (multi 512 640 1024 768) (cubeData (squareData yJR642 yJR819 yJR657 yJR847) (squareData yJR648 yJR830 yJR662 yJR854) (squareData yJR644 yJR821 yJR659 yJR849) (squareData yJR650 yJR832 yJR664 yJR856)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR165 : Subdivision specJR :=
  .box (multi 384 640 512 640) (multi 448 768 1024 768) (cubeData (squareData yJR518 yJR658 yJR539 yJR667) (squareData yJR523 yJR663 yJR544 yJR669) (squareData yJR519 yJR659 yJR540 yJR668) (squareData yJR524 yJR664 yJR545 yJR670)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR166 : Subdivision specJR :=
  .box (multi 448 640 512 640) (multi 512 768 1024 768) (cubeData (squareData yJR658 yJR848 yJR667 yJR875) (squareData yJR663 yJR855 yJR669 yJR880) (squareData yJR659 yJR849 yJR668 yJR876) (squareData yJR664 yJR856 yJR670 yJR881)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR167 : Subdivision specJR :=
  .box (multi 256 512 512 768) (multi 384 640 1024 896) (cubeData (squareData yJR307 yJR502 yJR324 yJR519) (squareData yJR314 yJR509 yJR329 yJR524) (squareData yJR308 yJR503 yJR325 yJR520) (squareData yJR315 yJR510 yJR330 yJR525)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR168 : Subdivision specJR :=
  .box (multi 256 512 512 896) (multi 384 640 1024 1024) (cubeData (squareData yJR308 yJR503 yJR325 yJR520) (squareData yJR315 yJR510 yJR330 yJR525) (squareData yJR309 yJR504 yJR326 yJR521) (squareData yJR316 yJR511 yJR331 yJR526)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR169 : Subdivision specJR :=
  .box (multi 256 640 512 768) (multi 384 704 1024 1024) (cubeData (squareData yJR324 yJR519 yJR332 yJR527) (squareData yJR329 yJR524 yJR335 yJR530) (squareData yJR326 yJR521 yJR334 yJR529) (squareData yJR331 yJR526 yJR337 yJR532)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR170 : Subdivision specJR :=
  .box (multi 256 704 512 768) (multi 384 768 1024 896) (cubeData (squareData yJR332 yJR527 yJR344 yJR540) (squareData yJR335 yJR530 yJR349 yJR545) (squareData yJR333 yJR528 yJR345 yJR541) (squareData yJR336 yJR531 yJR350 yJR546)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR171 : Subdivision specJR :=
  .box (multi 256 704 512 896) (multi 384 768 1024 1024) (cubeData (squareData yJR333 yJR528 yJR345 yJR541) (squareData yJR336 yJR531 yJR350 yJR546) (squareData yJR334 yJR529 yJR346 yJR542) (squareData yJR337 yJR532 yJR351 yJR547)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR172 : Subdivision specJR :=
  .box (multi 384 512 512 768) (multi 448 640 1024 896) (cubeData (squareData yJR502 yJR644 yJR519 yJR659) (squareData yJR509 yJR650 yJR524 yJR664) (squareData yJR503 yJR645 yJR520 yJR660) (squareData yJR510 yJR651 yJR525 yJR665)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR173 : Subdivision specJR :=
  .box (multi 384 512 512 896) (multi 448 640 1024 1024) (cubeData (squareData yJR503 yJR645 yJR520 yJR660) (squareData yJR510 yJR651 yJR525 yJR665) (squareData yJR504 yJR646 yJR521 yJR661) (squareData yJR511 yJR652 yJR526 yJR666)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR174 : Subdivision specJR :=
  .box (multi 448 512 512 768) (multi 512 576 1024 1024) (cubeData (squareData yJR644 yJR821 yJR653 yJR835) (squareData yJR650 yJR832 yJR655 yJR837) (squareData yJR646 yJR823 yJR654 yJR836) (squareData yJR652 yJR834 yJR656 yJR838)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR175 : Subdivision specJR :=
  .box (multi 448 576 512 768) (multi 512 640 1024 1024) (cubeData (squareData yJR653 yJR835 yJR659 yJR849) (squareData yJR655 yJR837 yJR664 yJR856) (squareData yJR654 yJR836 yJR661 yJR851) (squareData yJR656 yJR838 yJR666 yJR858)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR176 : Subdivision specJR :=
  .box (multi 384 640 512 768) (multi 512 704 1024 896) (cubeData (squareData yJR519 yJR849 yJR527 yJR861) (squareData yJR524 yJR856 yJR530 yJR864) (squareData yJR520 yJR850 yJR528 yJR862) (squareData yJR525 yJR857 yJR531 yJR865)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR177 : Subdivision specJR :=
  .box (multi 384 704 512 768) (multi 512 768 1024 896) (cubeData (squareData yJR527 yJR861 yJR540 yJR876) (squareData yJR530 yJR864 yJR545 yJR881) (squareData yJR528 yJR862 yJR541 yJR877) (squareData yJR531 yJR865 yJR546 yJR882)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR178 : Subdivision specJR :=
  .box (multi 384 640 512 896) (multi 512 704 1024 1024) (cubeData (squareData yJR520 yJR850 yJR528 yJR862) (squareData yJR525 yJR857 yJR531 yJR865) (squareData yJR521 yJR851 yJR529 yJR863) (squareData yJR526 yJR858 yJR532 yJR866)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR179 : Subdivision specJR :=
  .box (multi 384 704 512 896) (multi 512 768 1024 1024) (cubeData (squareData yJR528 yJR862 yJR541 yJR877) (squareData yJR531 yJR865 yJR546 yJR882) (squareData yJR529 yJR863 yJR542 yJR878) (squareData yJR532 yJR866 yJR547 yJR883)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR180 : Subdivision specJR :=
  .box (multi 256 768 512 768) (multi 384 832 1024 1024) (cubeData (squareData yJR344 yJR540 yJR354 yJR550) (squareData yJR349 yJR545 yJR356 yJR552) (squareData yJR346 yJR542 yJR355 yJR551) (squareData yJR351 yJR547 yJR357 yJR553)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR181 : Subdivision specJR :=
  .box (multi 256 832 512 768) (multi 384 896 1024 1024) (cubeData (squareData yJR354 yJR550 yJR361 yJR557) (squareData yJR356 yJR552 yJR364 yJR560) (squareData yJR355 yJR551 yJR363 yJR559) (squareData yJR357 yJR553 yJR366 yJR562)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR182 : Subdivision specJR :=
  .box (multi 384 768 512 768) (multi 512 896 1024 1024) (cubeData (squareData yJR540 yJR876 yJR557 yJR891) (squareData yJR545 yJR881 yJR560 yJR894) (squareData yJR542 yJR878 yJR559 yJR893) (squareData yJR547 yJR883 yJR562 yJR896)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR183 : Subdivision specJR :=
  .box (multi 256 896 512 896) (multi 384 960 1024 1024) (cubeData (squareData yJR362 yJR558 yJR370 yJR563) (squareData yJR365 yJR561 yJR373 yJR565) (squareData yJR363 yJR559 yJR372 yJR564) (squareData yJR366 yJR562 yJR375 yJR566)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR184 : Subdivision specJR :=
  .box (multi 384 896 512 896) (multi 512 1024 1024 1024) (cubeData (squareData yJR558 yJR892 yJR567 yJR901) (squareData yJR561 yJR895 yJR569 yJR903) (squareData yJR559 yJR893 yJR568 yJR902) (squareData yJR562 yJR896 yJR570 yJR904)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR185 : Subdivision specJR :=
  .box (multi 512 0 0 0) (multi 768 256 256 512) (cubeData (squareData yJR671 yJR1256 yJR713 yJR1296) (squareData yJR674 yJR1262 yJR719 yJR1307) (squareData yJR672 yJR1257 yJR715 yJR1298) (squareData yJR675 yJR1263 yJR721 yJR1309)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR186 : Subdivision specJR :=
  .box (multi 512 0 256 0) (multi 640 256 512 512) (cubeData (squareData yJR674 yJR1020 yJR719 yJR1059) (squareData yJR677 yJR1023 yJR725 yJR1065) (squareData yJR675 yJR1021 yJR721 yJR1061) (squareData yJR678 yJR1024 yJR727 yJR1067)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR187 : Subdivision specJR :=
  .box (multi 640 0 256 0) (multi 768 256 512 512) (cubeData (squareData yJR1020 yJR1262 yJR1059 yJR1307) (squareData yJR1023 yJR1265 yJR1065 yJR1313) (squareData yJR1021 yJR1263 yJR1061 yJR1309) (squareData yJR1024 yJR1266 yJR1067 yJR1315)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR188 : Subdivision specJR :=
  .box (multi 512 256 0 256) (multi 768 384 256 512) (cubeData (squareData yJR714 yJR1297 yJR762 yJR1334) (squareData yJR720 yJR1308 yJR768 yJR1343) (squareData yJR715 yJR1298 yJR763 yJR1335) (squareData yJR721 yJR1309 yJR769 yJR1344)) (by decide +kernel)
set_option maxHeartbeats 5000000 in
def bJR189 : Subdivision specJR :=
  .box (multi 512 256 256 256) (multi 640 384 512 512) (cubeData (squareData yJR720 yJR1060 yJR768 yJR1096) (squareData yJR726 yJR1066 yJR774 yJR1102) (squareData yJR721 yJR1061 yJR769 yJR1097) (squareData yJR727 yJR1067 yJR775 yJR1103)) (by decide +kernel)

end MaxTerm513
