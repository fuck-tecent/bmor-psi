import Mathlib
import Conjectures.Goldbach.BealFourBox.K002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

namespace OAI.NumberTheory.Beal.Klein.Pack
private def ak003x17 : E := .sub (.mul (.mul (.mul (.num 10) (.var 0)) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 0) 4)) (.var 2)) (.pow (.var 1) 5))
private def ak003x18 : E := .mul (.pow (.var 1) 2) (.pow (.var 2) 2)
private def ak003x20 : E := .mul (.num 2) (.var 2)
private def ak003x21 : E := .mul ak003x20 (.var 0)
private def ak003x34 : E := .sub (.mul (.mul (.mul (.num 10) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 0) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 1) 4)) (.var 0)) (.pow (.var 2) 5))
private def ak003x35 : E := .mul (.num 2) (.var 0)
private def ak003x36 : E := .mul ak003x35 (.var 1)
private def ak003x38 : E := .mul (.pow (.var 2) 2) (.pow (.var 2) 2)
private def ak003x42 : E := .mul (.num 10) (.var 2)
private def ak003x46 : E := .mul (.num 5) (.pow (.var 2) 4)
private def ak003x50 : E := .sub (.mul (.mul ak003x42 (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.add (.mul ak003x46 (.var 1)) (.pow (.var 0) 5))
private def ak003x51 : E := .mul (.pow (.var 2) 2) (.pow (.var 0) 2)
private def ak003x55 : E := .add (.add (.mul ak003x17 (.sub ak003x18 (.mul ak003x21 (.pow (.var 0) 2)))) (.mul ak003x34 (.sub (.mul ak003x21 ak003x36) ak003x38))) (.mul ak003x50 (.sub ak003x51 (.mul (.pow (.var 1) 2) ak003x36)))
private def ak003x56 : E := .mul (.divN (.num 1) 1) ak003x55
private def ak003x61 : E := .add (.add (.mul (.var 0) (.pow (.var 2) 2)) (.mul (.var 1) (.pow (.var 1) 2))) (.mul (.var 2) ak003x21)
private def ak003x66 : E := .mul (.mul (.num 2) (.var 1)) (.var 2)
private def ak003x70 : E := .add (.add (.mul (.var 0) (.pow (.var 0) 2)) (.mul (.var 1) ak003x66)) (.mul (.var 2) (.pow (.var 1) 2))
private def ak003x78 : E := .mul (.var 2) (.pow (.var 2) 2)
private def ak003x79 : E := .add (.add (.mul (.var 0) ak003x36) (.mul (.var 1) (.pow (.var 0) 2))) ak003x78
private def ak003x83 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x17 (.pow ak003x61 2)) (.mul ak003x34 (.pow ak003x70 2))) (.mul ak003x50 (.mul (.mul (.num 2) ak003x61) ak003x79)))
private def ak003x85 : E := .mul (.pow (.var 0) 2) (.pow (.var 1) 2)
private def ak003x97 : E := .add (.add (.mul ak003x17 (.sub ak003x85 (.mul (.pow (.var 2) 2) ak003x66))) (.mul ak003x34 (.sub ak003x51 (.mul ak003x36 (.pow (.var 1) 2))))) (.mul ak003x50 (.sub (.mul ak003x36 ak003x66) (.mul (.pow (.var 0) 2) (.pow (.var 0) 2))))
private def ak003x98 : E := .mul (.divN (.num 1) 1) ak003x97
private def ak003x107 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x17 (.pow ak003x79 2)) (.mul ak003x34 (.mul (.mul (.num 2) ak003x70) ak003x61))) (.mul ak003x50 (.pow ak003x70 2)))
private def ak003x118 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x17 (.mul (.mul (.num 2) ak003x79) ak003x70)) (.mul ak003x34 (.pow ak003x79 2))) (.mul ak003x50 (.pow ak003x61 2)))
private def ak003x131 : E := .add (.add (.mul ak003x17 (.sub (.mul ak003x66 ak003x21) (.mul (.pow (.var 1) 2) (.pow (.var 1) 2)))) (.mul ak003x34 (.sub ak003x18 (.mul (.pow (.var 0) 2) ak003x21)))) (.mul ak003x50 (.sub ak003x85 (.mul ak003x66 (.pow (.var 2) 2))))
private def ak003x132 : E := .mul (.divN (.num 1) 1) ak003x131
private def ak003x141 : E := .add (.add (.mul (.var 0) (.sub (.mul ak003x56 ak003x83) (.mul ak003x98 ak003x107))) (.mul (.var 1) (.sub (.mul ak003x98 ak003x118) (.mul ak003x132 ak003x83)))) (.mul (.var 2) (.sub (.mul ak003x132 ak003x107) (.mul ak003x56 ak003x118)))
private def ak003x142 : E := .divR ak003x141
private def ak003x143 : E := .pow ak003x142 2
private def ak003x152 : E := .sub (.mul (.mul (.mul (.num 5) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.add (.add (.mul (.pow (.var 0) 5) (.var 2)) (.mul (.pow (.var 1) 5) (.var 0))) (.mul (.pow (.var 2) 5) (.var 1)))
private def ak003x166 : E := .divN (.neg (.add (.add (.mul (.pow (.var 0) 3) (.var 1)) (.mul (.pow (.var 1) 3) (.var 2))) (.mul (.pow (.var 2) 3) (.var 0)))) 2
private def ak003x180 : E := .add (.add (.add (.pow ak003x152 7) (.mul (.mul (.num 938) (.pow ak003x152 5)) (.pow ak003x166 3))) (.mul (.mul (.num 9288) (.pow ak003x152 3)) (.pow ak003x166 6))) (.mul (.mul (.num 23328) ak003x152) (.pow ak003x166 9))
private def ak003x192 : E := .mul (.num 3888) (.pow ak003x166 7)
private def ak003x204 : E := .divN (.add (.add (.mul ak003x17 ak003x131) (.mul ak003x34 ak003x55)) (.mul ak003x50 ak003x97)) 11
private def ak003x207 : E := .sub (.sub (.mul (.mul (.num 21) (.pow ak003x152 4)) ak003x166) (.add (.mul (.mul (.num 612) (.pow ak003x152 2)) (.pow ak003x166 4)) ak003x192)) (.mul (.add (.mul (.mul (.num 66) ak003x152) (.pow ak003x166 2)) ak003x204) ak003x204)
private def ak003x209 : E := .add ak003x180 (.mul ak003x207 ak003x204)
private def ak003x211 : E := .mul (.var 3) (.var 0)
private def ak003x213 : E := .mul (.var 3) (.var 1)
private def ak003x216 : E := .mul (.var 3) (.var 2)
private def ak003x223 : E := .divN (.neg (.add (.add (.mul (.pow ak003x211 3) ak003x213) (.mul (.pow ak003x213 3) ak003x216)) (.mul (.pow ak003x216 3) ak003x211))) 2
private def ak003x225 : E := .mul (.pow (.var 3) 4) ak003x166
private def ak003x240 : E := .sub (.mul (.mul (.mul (.num 5) (.pow ak003x211 2)) (.pow ak003x213 2)) (.pow ak003x216 2)) (.add (.add (.mul (.pow ak003x211 5) ak003x216) (.mul (.pow ak003x213 5) ak003x211)) (.mul (.pow ak003x216 5) ak003x213))
private def ak003x242 : E := .mul (.pow (.var 3) 6) ak003x152
private def ak003x250 : E := .sub (.mul (.mul (.mul (.num 10) ak003x211) (.pow ak003x213 2)) (.pow ak003x216 2)) (.add (.mul (.mul (.num 5) (.pow ak003x211 4)) ak003x216) (.pow ak003x213 5))
private def ak003x252 : E := .mul (.mul (.num 2) ak003x213) ak003x216
private def ak003x254 : E := .mul (.mul (.num 2) ak003x216) ak003x211
private def ak003x266 : E := .sub (.mul (.mul (.mul (.num 10) ak003x213) (.pow ak003x216 2)) (.pow ak003x211 2)) (.add (.mul (.mul (.num 5) (.pow ak003x213 4)) ak003x211) (.pow ak003x216 5))
private def ak003x267 : E := .mul (.pow ak003x213 2) (.pow ak003x216 2)
private def ak003x279 : E := .sub (.mul (.mul (.mul (.num 10) ak003x216) (.pow ak003x211 2)) (.pow ak003x213 2)) (.add (.mul (.mul (.num 5) (.pow ak003x216 4)) ak003x213) (.pow ak003x211 5))
private def ak003x280 : E := .mul (.pow ak003x211 2) (.pow ak003x213 2)
private def ak003x284 : E := .add (.add (.mul ak003x250 (.sub (.mul ak003x252 ak003x254) (.mul (.pow ak003x213 2) (.pow ak003x213 2)))) (.mul ak003x266 (.sub ak003x267 (.mul (.pow ak003x211 2) ak003x254)))) (.mul ak003x279 (.sub ak003x280 (.mul ak003x252 (.pow ak003x216 2))))
private def ak003x290 : E := .mul (.mul (.num 2) ak003x211) ak003x213
private def ak003x296 : E := .mul (.pow ak003x216 2) (.pow ak003x211 2)
private def ak003x300 : E := .add (.add (.mul ak003x250 (.sub ak003x267 (.mul ak003x254 (.pow ak003x211 2)))) (.mul ak003x266 (.sub (.mul ak003x254 ak003x290) (.mul (.pow ak003x216 2) (.pow ak003x216 2))))) (.mul ak003x279 (.sub ak003x296 (.mul (.pow ak003x213 2) ak003x290)))
private def ak003x314 : E := .add (.add (.mul ak003x250 (.sub ak003x280 (.mul (.pow ak003x216 2) ak003x252))) (.mul ak003x266 (.sub ak003x296 (.mul ak003x290 (.pow ak003x213 2))))) (.mul ak003x279 (.sub (.mul ak003x290 ak003x252) (.mul (.pow ak003x211 2) (.pow ak003x211 2))))
private def ak003x317 : E := .divN (.add (.add (.mul ak003x250 ak003x284) (.mul ak003x266 ak003x300)) (.mul ak003x279 ak003x314)) 11
private def ak003x319 : E := .mul (.pow (.var 3) 14) ak003x204
private def ak003x320 : E := .mul (.divN (.num 1) 1) ak003x300
private def ak003x325 : E := .add (.add (.mul ak003x211 (.pow ak003x216 2)) (.mul ak003x213 (.pow ak003x213 2))) (.mul ak003x216 ak003x254)
private def ak003x332 : E := .add (.add (.mul ak003x211 (.pow ak003x211 2)) (.mul ak003x213 ak003x252)) (.mul ak003x216 (.pow ak003x213 2))
private def ak003x341 : E := .add (.add (.mul ak003x211 ak003x290) (.mul ak003x213 (.pow ak003x211 2))) (.mul ak003x216 (.pow ak003x216 2))
private def ak003x345 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x250 (.pow ak003x325 2)) (.mul ak003x266 (.pow ak003x332 2))) (.mul ak003x279 (.mul (.mul (.num 2) ak003x325) ak003x341)))
private def ak003x347 : E := .mul (.divN (.num 1) 1) ak003x314
private def ak003x356 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x250 (.pow ak003x341 2)) (.mul ak003x266 (.mul (.mul (.num 2) ak003x332) ak003x325))) (.mul ak003x279 (.pow ak003x332 2)))
private def ak003x367 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x250 (.mul (.mul (.num 2) ak003x341) ak003x332)) (.mul ak003x266 (.pow ak003x341 2))) (.mul ak003x279 (.pow ak003x325 2)))
private def ak003x369 : E := .mul (.divN (.num 1) 1) ak003x284
private def ak003x378 : E := .add (.add (.mul ak003x211 (.sub (.mul ak003x320 ak003x345) (.mul ak003x347 ak003x356))) (.mul ak003x213 (.sub (.mul ak003x347 ak003x367) (.mul ak003x369 ak003x345)))) (.mul ak003x216 (.sub (.mul ak003x369 ak003x356) (.mul ak003x320 ak003x367)))
private def ak003x379 : E := .divR ak003x378
private def ak003x381 : E := .mul (.pow (.var 3) 21) ak003x142
private def ak003x390 : E := .sub (.mul (.mul ak003x42 (.pow (.var 3) 2)) (.pow (.var 4) 2)) (.add (.mul ak003x46 (.var 4)) (.pow (.var 3) 5))
private def ak003x391 : E := .mul (.pow (.var 3) 2) (.pow (.var 4) 2)
private def ak003x393 : E := .mul (.mul (.num 2) (.var 4)) (.var 2)
private def ak003x404 : E := .sub (.mul (.mul (.mul (.num 10) (.var 3)) (.pow (.var 4) 2)) (.pow (.var 2) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 3) 4)) (.var 2)) (.pow (.var 4) 5))
private def ak003x405 : E := .mul ak003x20 (.var 3)
private def ak003x418 : E := .sub (.mul (.mul (.mul (.num 10) (.var 4)) (.pow (.var 2) 2)) (.pow (.var 3) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 4) 4)) (.var 3)) (.pow (.var 2) 5))
private def ak003x419 : E := .mul (.pow (.var 4) 2) (.pow (.var 2) 2)
private def ak003x423 : E := .add (.add (.mul ak003x390 (.sub ak003x391 (.mul ak003x393 (.pow (.var 2) 2)))) (.mul ak003x404 (.sub (.mul ak003x393 ak003x405) (.mul (.pow (.var 4) 2) (.pow (.var 4) 2))))) (.mul ak003x418 (.sub ak003x419 (.mul (.pow (.var 3) 2) ak003x405)))
private def ak003x424 : E := .mul (.divN (.num 1) 1) ak003x423
private def ak003x427 : E := .divN (.neg .radical) 35
private def ak003x432 : E := .add (.add (.mul (.var 2) ak003x405) (.mul (.var 3) (.pow (.var 2) 2))) (.mul (.var 4) (.pow (.var 4) 2))
private def ak003x435 : E := .mul (.mul (.num 2) (.var 3)) (.var 4)
private def ak003x439 : E := .add (.add ak003x78 (.mul (.var 3) ak003x435)) (.mul (.var 4) (.pow (.var 3) 2))
private def ak003x448 : E := .add (.add (.mul (.var 2) (.pow (.var 4) 2)) (.mul (.var 3) (.pow (.var 3) 2))) (.mul (.var 4) ak003x393)
private def ak003x458 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x390 (.pow ak003x448 2)) (.mul ak003x404 (.pow ak003x439 2))) (.mul ak003x418 (.mul (.mul (.num 2) ak003x448) ak003x432)))
private def ak003x460 : E := .add (.mul (.var 0) (.mul ak003x427 (.sub (.mul ak003x432 ak003x404) (.mul ak003x439 ak003x390)))) (.mul (.var 1) ak003x458)
private def ak003x462 : E := .mul (.pow (.var 2) 2) (.pow (.var 3) 2)
private def ak003x473 : E := .add (.add (.mul ak003x390 (.sub ak003x462 (.mul (.pow (.var 4) 2) ak003x435))) (.mul ak003x404 (.sub ak003x419 (.mul ak003x405 (.pow (.var 3) 2))))) (.mul ak003x418 (.sub (.mul ak003x405 ak003x435) ak003x38))
private def ak003x474 : E := .mul (.divN (.num 1) 1) ak003x473
private def ak003x488 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x390 (.pow ak003x432 2)) (.mul ak003x404 (.mul (.mul (.num 2) ak003x439) ak003x448))) (.mul ak003x418 (.pow ak003x439 2)))
private def ak003x490 : E := .add (.mul (.var 0) (.mul ak003x427 (.sub (.mul ak003x448 ak003x390) (.mul ak003x432 ak003x418)))) (.mul (.var 1) ak003x488)
private def ak003x506 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak003x390 (.mul (.mul (.num 2) ak003x432) ak003x439)) (.mul ak003x404 (.pow ak003x432 2))) (.mul ak003x418 (.pow ak003x448 2)))
private def ak003x508 : E := .add (.mul (.var 0) (.mul ak003x427 (.sub (.mul ak003x439 ak003x418) (.mul ak003x448 ak003x404)))) (.mul (.var 1) ak003x506)
private def ak003x521 : E := .add (.add (.mul ak003x390 (.sub (.mul ak003x435 ak003x393) (.mul (.pow (.var 3) 2) (.pow (.var 3) 2)))) (.mul ak003x404 (.sub ak003x391 (.mul (.pow (.var 2) 2) ak003x393)))) (.mul ak003x418 (.sub ak003x462 (.mul ak003x435 (.pow (.var 4) 2))))
private def ak003x522 : E := .mul (.divN (.num 1) 1) ak003x521
private def ak003x531 : E := .add (.add (.mul (.var 2) (.sub (.mul ak003x424 ak003x460) (.mul ak003x474 ak003x490))) (.mul (.var 3) (.sub (.mul ak003x474 ak003x508) (.mul ak003x522 ak003x460)))) (.mul (.var 4) (.sub (.mul ak003x522 ak003x490) (.mul ak003x424 ak003x508)))
private def ak003x532 : E := .divR ak003x531
private def ak003x541 : E := .sub (.mul (.mul (.mul (.num 5) (.pow (.var 2) 2)) (.pow (.var 3) 2)) (.pow (.var 4) 2)) (.add (.add (.mul (.pow (.var 2) 5) (.var 4)) (.mul (.pow (.var 3) 5) (.var 2))) (.mul (.pow (.var 4) 5) (.var 3)))
private def ak003x551 : E := .divN (.neg (.add (.add (.mul (.pow (.var 2) 3) (.var 3)) (.mul (.pow (.var 3) 3) (.var 4))) (.mul (.pow (.var 4) 3) (.var 2)))) 2
private def ak003x558 : E := .divN (.add (.add (.mul ak003x390 ak003x521) (.mul ak003x404 ak003x423)) (.mul ak003x418 ak003x473)) 11
private def ak003x560 : E := .add (.pow ak003x541 3) (.mul (.mul (.num 2) ak003x551) ak003x558)
private def ak003x575 : E := .add (.add (.mul (.var 2) (.sub (.mul ak003x424 ak003x458) (.mul ak003x474 ak003x488))) (.mul (.var 3) (.sub (.mul ak003x474 ak003x506) (.mul ak003x522 ak003x458)))) (.mul (.var 4) (.sub (.mul ak003x522 ak003x488) (.mul ak003x424 ak003x506)))
private def ak003x578 : E := .add (.mul (.var 0) ak003x560) (.mul (.var 1) (.divR ak003x575))
private def ak003x582 : E := .mul ak003x427 (.sub (.mul ak003x61 ak003x17) (.mul ak003x79 ak003x50))
private def ak003x587 : E := .mul ak003x427 (.sub (.mul ak003x79 ak003x34) (.mul ak003x70 ak003x17))
private def ak003x595 : E := .mul ak003x427 (.sub (.mul ak003x70 ak003x50) (.mul ak003x61 ak003x34))
private def ak003x604 : E := .add (.add (.mul (.var 0) (.sub (.mul ak003x582 ak003x83) (.mul ak003x587 ak003x107))) (.mul (.var 1) (.sub (.mul ak003x587 ak003x118) (.mul ak003x595 ak003x83)))) (.mul (.var 2) (.sub (.mul ak003x595 ak003x107) (.mul ak003x582 ak003x118)))
private def ak003x605 : E := .divR ak003x604
private def ak003x615 : E := .neg (.add (.add (.mul (.mul (.num 52) (.pow ak003x152 2)) (.pow ak003x166 2)) (.mul ak003x152 ak003x204)) (.mul (.num 216) (.pow ak003x166 5)))
private def ak003x616 : E := .num 0
private def ak003x617 : E := .mul ak003x616 (.var 2)
private def ak003x619 : E := .divN (.neg (.num 1)) 5
private def ak003x621 : E := .mul ak003x616 (.var 4)
private def ak003x627 : E := .mul ak003x616 (.var 3)
private def ak003x628 : E := .mul (.num 2) ak003x616
private def ak003x629 : E := .mul ak003x628 (.var 4)
private def ak003x632 : E := .mul ak003x621 (.var 4)
private def ak003x636 : E := .mul (.add (.mul (.add ak003x617 (.mul (.num 2) (.add (.mul ak003x619 (.var 3)) ak003x621))) (.var 2)) (.mul (.num 3) (.add (.mul (.add ak003x627 ak003x629) (.var 3)) ak003x632))) (.var 2)
private def ak003x637 : E := .mul (.num 3) ak003x616
private def ak003x638 : E := .mul ak003x637 (.var 4)
private def ak003x641 : E := .mul ak003x638 (.var 4)
private def ak003x650 : E := .mul (.add ak003x636 (.mul (.num 2) (.add (.mul (.add (.mul (.add ak003x627 ak003x638) (.var 3)) ak003x641) (.var 3)) (.mul (.mul (.mul ak003x619 (.var 4)) (.var 4)) (.var 4))))) (.var 2)
private def ak003x651 : E := .mul (.num 2) ak003x619
private def ak003x663 : E := .add (.mul (.add (.mul (.add (.mul (.add ak003x627 (.mul ak003x651 (.var 4))) (.var 3)) ak003x641) (.var 3)) (.mul (.mul ak003x629 (.var 4)) (.var 4))) (.var 3)) (.mul (.mul ak003x632 (.var 4)) (.var 4))
private def ak003x665 : E := .mul (.num 1) (.add ak003x650 ak003x663)
private def ak003x666 : E := .mul (.var 2) ak003x628
private def ak003x667 : E := .mul (.var 3) ak003x619
private def ak003x669 : E := .mul (.var 4) ak003x616
private def ak003x670 : E := .add (.add ak003x666 ak003x667) ak003x669
private def ak003x672 : E := .mul (.var 2) ak003x619
private def ak003x673 : E := .mul (.var 3) ak003x616
private def ak003x674 : E := .add ak003x672 ak003x673
private def ak003x675 : E := .add ak003x674 ak003x669
private def ak003x678 : E := .mul (.var 2) ak003x616
private def ak003x679 : E := .add ak003x678 ak003x673
private def ak003x680 : E := .add ak003x679 ak003x669
private def ak003x681 : E := .mul (.var 4) ak003x680
private def ak003x682 : E := .add (.add (.mul (.var 2) ak003x670) (.mul (.var 3) ak003x675)) ak003x681
private def ak003x685 : E := .mul (.var 3) ak003x680
private def ak003x687 : E := .add (.add (.mul (.var 2) ak003x675) ak003x685) ak003x681
private def ak003x690 : E := .mul (.var 2) ak003x680
private def ak003x692 : E := .mul (.var 4) ak003x619
private def ak003x693 : E := .add ak003x679 ak003x692
private def ak003x695 : E := .add (.add ak003x690 ak003x685) (.mul (.var 4) ak003x693)
private def ak003x697 : E := .add (.add (.mul (.var 2) ak003x682) (.mul (.var 3) ak003x687)) (.mul (.var 4) ak003x695)
private def ak003x702 : E := .add (.add ak003x678 (.mul (.var 3) ak003x628)) ak003x692
private def ak003x706 : E := .add (.add ak003x678 ak003x667) ak003x669
private def ak003x708 : E := .add (.add ak003x690 (.mul (.var 3) ak003x702)) (.mul (.var 4) ak003x706)
private def ak003x713 : E := .add (.add ak003x690 (.mul (.var 3) ak003x706)) ak003x681
private def ak003x715 : E := .add (.add (.mul (.var 2) ak003x687) (.mul (.var 3) ak003x708)) (.mul (.var 4) ak003x713)
private def ak003x724 : E := .add ak003x674 (.mul (.var 4) ak003x628)
private def ak003x726 : E := .add (.add (.mul (.var 2) ak003x693) ak003x685) (.mul (.var 4) ak003x724)
private def ak003x728 : E := .add (.add (.mul (.var 2) ak003x695) (.mul (.var 3) ak003x713)) (.mul (.var 4) ak003x726)
private def ak003x731 : E := .mul (.num 1) (.add (.add (.mul ak003x697 ak003x522) (.mul ak003x715 ak003x424)) (.mul ak003x728 ak003x474))
private def ak003x733 : E := .neg (.pow ak003x541 2)
private def ak003x739 : E := .mul (.num 1) (.add (.add (.mul ak003x697 ak003x508) (.mul ak003x715 ak003x490)) (.mul ak003x728 ak003x460))
private def ak003x746 : E := .mul (.var 1) (.sub (.mul (.mul (.neg (.num 126)) ak003x541) (.pow ak003x551 2)) ak003x558)
private def ak003x751 : E := .add (.add (.mul ak003x522 ak003x682) (.mul ak003x424 ak003x687)) (.mul ak003x474 ak003x695)
private def ak003x757 : E := .add (.add (.mul ak003x522 ak003x687) (.mul ak003x424 ak003x708)) (.mul ak003x474 ak003x713)
private def ak003x764 : E := .add (.add (.mul ak003x522 ak003x695) (.mul ak003x424 ak003x713)) (.mul ak003x474 ak003x726)
private def ak003x767 : E := .mul (.num 1) (.add (.add (.mul ak003x751 ak003x522) (.mul ak003x757 ak003x424)) (.mul ak003x764 ak003x474))
private def ak003x769 : E := .mul (.neg ak003x541) ak003x558
private def ak003x775 : E := .mul (.num 1) (.add (.add (.mul ak003x751 ak003x508) (.mul ak003x757 ak003x490)) (.mul ak003x764 ak003x460))
private def ak003x784 : E := .mul (.var 1) (.sub (.mul (.mul (.num 37) (.pow ak003x541 3)) ak003x551) (.mul (.mul (.num 108) ak003x541) (.pow ak003x551 4)))
private def ak003x797 : E := .add (.mul (.add (.add (.mul ak003x508 ak003x682) (.mul ak003x490 ak003x687)) (.mul ak003x460 ak003x695)) ak003x508) (.mul (.add (.add (.mul ak003x508 ak003x687) (.mul ak003x490 ak003x708)) (.mul ak003x460 ak003x713)) ak003x490)
private def ak003x805 : E := .mul (.num 1) (.add ak003x797 (.mul (.add (.add (.mul ak003x508 ak003x695) (.mul ak003x490 ak003x713)) (.mul ak003x460 ak003x726)) ak003x460))
private def ak003x823 : E := .sub (.add (.add (.pow ak003x541 4) (.mul (.mul (.num 7524) (.pow ak003x541 2)) (.pow ak003x551 3))) (.mul (.mul (.mul (.num 93) ak003x541) ak003x551) ak003x558)) (.mul (.num 1944) (.pow ak003x551 6))
private def ak003x825 : E := .add (.add (.mul (.pow (.var 0) 2) ak003x560) (.mul ak003x36 (.divR ak003x575))) (.mul (.pow (.var 1) 2) ak003x823)
private def ak003x829 : E := .mul ak003x474 ak003x680
private def ak003x830 : E := .add (.add (.mul ak003x522 ak003x670) (.mul ak003x424 ak003x675)) ak003x829
private def ak003x833 : E := .mul ak003x424 ak003x680
private def ak003x835 : E := .add (.add (.mul ak003x522 ak003x675) ak003x833) ak003x829
private def ak003x838 : E := .mul ak003x522 ak003x680
private def ak003x841 : E := .add (.add ak003x838 ak003x833) (.mul ak003x474 ak003x693)
private def ak003x843 : E := .add (.add (.mul ak003x522 ak003x830) (.mul ak003x424 ak003x835)) (.mul ak003x474 ak003x841)
private def ak003x849 : E := .add (.add ak003x838 (.mul ak003x424 ak003x702)) (.mul ak003x474 ak003x706)
private def ak003x854 : E := .add (.add ak003x838 (.mul ak003x424 ak003x706)) ak003x829
private def ak003x856 : E := .add (.add (.mul ak003x522 ak003x835) (.mul ak003x424 ak003x849)) (.mul ak003x474 ak003x854)
private def ak003x865 : E := .add (.add (.mul ak003x522 ak003x693) ak003x833) (.mul ak003x474 ak003x724)
private def ak003x867 : E := .add (.add (.mul ak003x522 ak003x841) (.mul ak003x424 ak003x854)) (.mul ak003x474 ak003x865)
private def ak003x870 : E := .mul (.num 1) (.add (.add (.mul ak003x843 ak003x522) (.mul ak003x856 ak003x424)) (.mul ak003x867 ak003x474))
private def ak003x881 : E := .sub (.add (.mul (.mul (.num 43) (.pow ak003x541 4)) ak003x551) (.mul (.mul (.num 216) (.pow ak003x541 2)) (.pow ak003x551 4))) (.mul (.mul (.mul (.num 18) ak003x541) (.pow ak003x551 2)) ak003x558)
private def ak003x884 : E := .sub ak003x881 (.mul (.num 3) (.pow ak003x558 2))
private def ak003x890 : E := .mul (.num 1) (.add (.add (.mul ak003x843 ak003x508) (.mul ak003x856 ak003x490)) (.mul ak003x867 ak003x460))
private def ak003x905 : E := .add (.add (.mul (.neg (.num 2)) (.pow ak003x541 5)) (.mul (.mul (.num 360) (.pow ak003x541 3)) (.pow ak003x551 3))) (.mul (.mul (.mul (.num 42) (.pow ak003x541 2)) ak003x551) ak003x558)
private def ak003x914 : E := .add (.mul (.var 0) (.mul (.mul (.neg (.num 2)) ak003x541) (.divR ak003x575))) (.mul (.var 1) (.sub (.add ak003x905 (.mul (.mul (.num 1944) ak003x541) (.pow ak003x551 6))) (.mul (.mul (.num 324) (.pow ak003x551 4)) ak003x558)))
private def ak003x927 : E := .add (.mul (.add (.add (.mul ak003x508 ak003x830) (.mul ak003x490 ak003x835)) (.mul ak003x460 ak003x841)) ak003x508) (.mul (.add (.add (.mul ak003x508 ak003x835) (.mul ak003x490 ak003x849)) (.mul ak003x460 ak003x854)) ak003x490)
private def ak003x935 : E := .mul (.num 1) (.add ak003x927 (.mul (.add (.add (.mul ak003x508 ak003x841) (.mul ak003x490 ak003x854)) (.mul ak003x460 ak003x865)) ak003x460))
private def ak003x946 : E := .add (.add (.mul (.mul (.num 86) (.pow ak003x541 3)) (.pow ak003x551 2)) (.mul (.mul (.num 2) (.pow ak003x541 2)) ak003x558)) (.mul (.mul (.num 432) ak003x541) (.pow ak003x551 5))
private def ak003x956 : E := .add (.mul (.pow (.var 0) 2) (.sub ak003x946 (.mul (.mul (.num 36) (.pow ak003x551 3)) ak003x558))) (.mul ak003x36 (.mul (.mul (.neg (.num 18)) (.divR ak003x575)) (.pow ak003x551 2)))
private def ak003x967 : E := .add (.sub (.mul (.mul (.neg (.num 1491)) (.pow ak003x541 4)) (.pow ak003x551 2)) (.mul (.mul (.num 2) (.pow ak003x541 3)) ak003x558)) (.mul (.mul (.num 9396) (.pow ak003x541 2)) (.pow ak003x551 5))
private def ak003x978 : E := .add ak003x956 (.mul (.pow (.var 1) 2) (.add (.add ak003x967 (.mul (.mul (.mul (.num 486) ak003x541) (.pow ak003x551 3)) ak003x558)) (.mul (.mul (.num 9) ak003x551) (.pow ak003x558 2))))
private def ak003x982 : E := .mul ak003x460 ak003x680
private def ak003x986 : E := .mul ak003x490 ak003x680
private def ak003x988 : E := .add (.add (.mul ak003x508 ak003x675) ak003x986) ak003x982
private def ak003x991 : E := .mul ak003x508 ak003x680
private def ak003x994 : E := .add (.add ak003x991 ak003x986) (.mul ak003x460 ak003x693)
private def ak003x997 : E := .mul (.add (.add (.mul ak003x508 (.add (.add (.mul ak003x508 ak003x670) (.mul ak003x490 ak003x675)) ak003x982)) (.mul ak003x490 ak003x988)) (.mul ak003x460 ak003x994)) ak003x508
private def ak003x1007 : E := .add (.add ak003x991 (.mul ak003x490 ak003x706)) ak003x982
private def ak003x1010 : E := .mul (.add (.add (.mul ak003x508 ak003x988) (.mul ak003x490 (.add (.add ak003x991 (.mul ak003x490 ak003x702)) (.mul ak003x460 ak003x706)))) (.mul ak003x460 ak003x1007)) ak003x490
private def ak003x1021 : E := .mul (.add (.add (.mul ak003x508 ak003x994) (.mul ak003x490 ak003x1007)) (.mul ak003x460 (.add (.add (.mul ak003x508 ak003x693) ak003x986) (.mul ak003x460 ak003x724)))) ak003x460
private def ak003x1023 : E := .mul (.num 1) (.add (.add ak003x997 ak003x1010) ak003x1021)
private def ak003x1029 : E := .mul (.num 3) (.pow (.var 0) 2)
private def ak003x1030 : E := .mul ak003x1029 (.var 1)
private def ak003x1043 : E := .sub (.add (.mul (.mul (.neg (.num 41)) (.pow ak003x541 4)) ak003x551) (.mul (.mul (.num 828) (.pow ak003x541 2)) (.pow ak003x551 4))) (.mul (.mul (.mul (.num 12) ak003x541) (.pow ak003x551 2)) ak003x558)
private def ak003x1049 : E := .add (.mul (.pow (.var 0) 3) (.mul (.mul (.neg (.num 4)) (.divR ak003x575)) ak003x551)) (.mul ak003x1030 (.add (.add ak003x1043 (.mul (.num 3888) (.pow ak003x551 7))) (.pow ak003x558 2)))
private def ak003x1051 : E := .mul (.mul (.num 3) (.var 0)) (.pow (.var 1) 2)
private def ak003x1071 : E := .sub (.sub (.mul (.mul (.neg (.num 115)) (.pow ak003x541 5)) ak003x551) (.mul (.mul (.num 428976) (.pow ak003x541 3)) (.pow ak003x551 4))) (.mul (.mul (.mul (.num 6570) (.pow ak003x541 2)) (.pow ak003x551 2)) ak003x558)
private def ak003x1081 : E := .add (.sub (.add ak003x1071 (.mul (.mul (.num 326592) ak003x541) (.pow ak003x551 7))) (.mul (.mul (.num 3) ak003x541) (.pow ak003x558 2))) (.mul (.mul (.num 1944) (.pow ak003x551 5)) ak003x558)
private def ak003x1083 : E := .add (.add ak003x1049 (.mul ak003x1051 (.mul (.mul (.mul (.neg (.num 78)) ak003x541) (.divR ak003x575)) ak003x551))) (.mul (.pow (.var 1) 3) ak003x1081)
private def ak003x1086 : E := .mul ak003x616 ak003x474
private def ak003x1091 : E := .mul ak003x616 ak003x424
private def ak003x1092 : E := .mul ak003x628 ak003x474
private def ak003x1095 : E := .mul ak003x1086 ak003x474
private def ak003x1098 : E := .add (.mul (.add (.mul ak003x616 ak003x522) (.mul (.num 2) (.add (.mul ak003x619 ak003x424) ak003x1086))) ak003x522) (.mul (.num 3) (.add (.mul (.add ak003x1091 ak003x1092) ak003x424) ak003x1095))
private def ak003x1100 : E := .mul ak003x637 ak003x474
private def ak003x1103 : E := .mul ak003x1100 ak003x474
private def ak003x1111 : E := .add (.mul ak003x1098 ak003x522) (.mul (.num 2) (.add (.mul (.add (.mul (.add ak003x1091 ak003x1100) ak003x424) ak003x1103) ak003x424) (.mul (.mul (.mul ak003x619 ak003x474) ak003x474) ak003x474)))
private def ak003x1124 : E := .add (.mul (.add (.mul (.add (.mul (.add ak003x1091 (.mul ak003x651 ak003x474)) ak003x424) ak003x1103) ak003x424) (.mul (.mul ak003x1092 ak003x474) ak003x474)) ak003x424) (.mul (.mul ak003x1095 ak003x474) ak003x474)
private def ak003x1126 : E := .mul (.num 1) (.add (.mul ak003x1111 ak003x522) ak003x1124)
private def ak003x1139 : E := .sub (.add (.mul (.neg (.num 16)) (.pow ak003x541 6)) (.mul (.mul (.num 99) (.pow ak003x541 4)) (.pow ak003x551 3))) (.mul (.mul (.mul (.num 27) (.pow ak003x541 3)) ak003x551) ak003x558)
private def ak003x1150 : E := .add (.sub (.add ak003x1139 (.mul (.mul (.num 972) (.pow ak003x541 2)) (.pow ak003x551 6))) (.mul (.mul (.mul (.num 324) ak003x541) (.pow ak003x551 4)) ak003x558)) (.mul (.mul (.num 27) (.pow ak003x551 2)) (.pow ak003x558 2))
private def ak003x1152 : E := .mul ak003x424 ak003x619
private def ak003x1154 : E := .mul ak003x474 ak003x616
private def ak003x1155 : E := .add (.add (.mul ak003x522 ak003x628) ak003x1152) ak003x1154
private def ak003x1158 : E := .mul ak003x424 ak003x616
private def ak003x1159 : E := .add (.mul ak003x522 ak003x619) ak003x1158
private def ak003x1160 : E := .add ak003x1159 ak003x1154
private def ak003x1163 : E := .mul ak003x522 ak003x616
private def ak003x1164 : E := .add ak003x1163 ak003x1158
private def ak003x1165 : E := .add ak003x1164 ak003x1154
private def ak003x1166 : E := .mul ak003x474 ak003x1165
private def ak003x1167 : E := .add (.add (.mul ak003x522 ak003x1155) (.mul ak003x424 ak003x1160)) ak003x1166
private def ak003x1170 : E := .mul ak003x424 ak003x1165
private def ak003x1172 : E := .add (.add (.mul ak003x522 ak003x1160) ak003x1170) ak003x1166
private def ak003x1175 : E := .mul ak003x522 ak003x1165
private def ak003x1177 : E := .mul ak003x474 ak003x619
private def ak003x1178 : E := .add ak003x1164 ak003x1177
private def ak003x1180 : E := .add (.add ak003x1175 ak003x1170) (.mul ak003x474 ak003x1178)
private def ak003x1187 : E := .add (.add ak003x1163 (.mul ak003x424 ak003x628)) ak003x1177
private def ak003x1191 : E := .add (.add ak003x1163 ak003x1152) ak003x1154
private def ak003x1193 : E := .add (.add ak003x1175 (.mul ak003x424 ak003x1187)) (.mul ak003x474 ak003x1191)
private def ak003x1198 : E := .add (.add ak003x1175 (.mul ak003x424 ak003x1191)) ak003x1166
private def ak003x1202 : E := .add (.mul (.add (.add (.mul ak003x522 ak003x1167) (.mul ak003x424 ak003x1172)) (.mul ak003x474 ak003x1180)) ak003x508) (.mul (.add (.add (.mul ak003x522 ak003x1172) (.mul ak003x424 ak003x1193)) (.mul ak003x474 ak003x1198)) ak003x490)
private def ak003x1209 : E := .add ak003x1159 (.mul ak003x474 ak003x628)
private def ak003x1211 : E := .add (.add (.mul ak003x522 ak003x1178) ak003x1170) (.mul ak003x474 ak003x1209)
private def ak003x1216 : E := .mul (.num 1) (.add ak003x1202 (.mul (.add (.add (.mul ak003x522 ak003x1180) (.mul ak003x424 ak003x1198)) (.mul ak003x474 ak003x1211)) ak003x460))
private def ak003x1235 : E := .sub (.sub (.mul (.mul (.neg (.num 3273)) (.pow ak003x541 5)) (.pow ak003x551 2)) (.mul (.mul (.num 29) (.pow ak003x541 4)) ak003x558)) (.mul (.mul (.num 16848) (.pow ak003x541 3)) (.pow ak003x551 5))
private def ak003x1244 : E := .mul (.mul (.mul (.num 135) ak003x541) ak003x551) (.pow ak003x558 2)
private def ak003x1247 : E := .add (.mul (.var 0) (.add (.mul (.mul (.mul (.neg (.num 18)) ak003x541) (.divR ak003x575)) (.pow ak003x551 2)) (.mul (.mul (.num 3) (.divR ak003x575)) ak003x558))) (.mul (.var 1) (.add (.add ak003x1235 (.mul (.mul (.mul (.num 1620) (.pow ak003x541 2)) (.pow ak003x551 3)) ak003x558)) ak003x1244))
private def ak003x1260 : E := .add (.mul (.add (.add (.mul ak003x508 ak003x1167) (.mul ak003x490 ak003x1172)) (.mul ak003x460 ak003x1180)) ak003x508) (.mul (.add (.add (.mul ak003x508 ak003x1172) (.mul ak003x490 ak003x1193)) (.mul ak003x460 ak003x1198)) ak003x490)
private def ak003x1268 : E := .mul (.num 1) (.add ak003x1260 (.mul (.add (.add (.mul ak003x508 ak003x1180) (.mul ak003x490 ak003x1198)) (.mul ak003x460 ak003x1211)) ak003x460))
private def ak003x1280 : E := .sub (.add (.mul (.mul (.num 73) (.pow ak003x541 5)) ak003x551) (.mul (.mul (.num 1152) (.pow ak003x541 3)) (.pow ak003x551 4))) (.mul (.mul (.mul (.num 96) (.pow ak003x541 2)) (.pow ak003x551 2)) ak003x558)
private def ak003x1290 : E := .sub (.sub (.add ak003x1280 (.mul (.mul (.num 3888) ak003x541) (.pow ak003x551 7))) (.mul (.mul (.num 5) ak003x541) (.pow ak003x558 2))) (.mul (.mul (.num 648) (.pow ak003x551 5)) ak003x558)
private def ak003x1309 : E := .sub (.sub (.mul (.mul (.num 221) (.pow ak003x541 6)) ak003x551) (.mul (.mul (.num 45846) (.pow ak003x541 4)) (.pow ak003x551 4))) (.mul (.mul (.mul (.num 3438) (.pow ak003x541 3)) (.pow ak003x551 2)) ak003x558)
private def ak003x1321 : E := .add (.sub (.sub ak003x1309 (.mul (.mul (.num 250776) (.pow ak003x541 2)) (.pow ak003x551 7))) (.mul (.mul (.num 27) (.pow ak003x541 2)) (.pow ak003x558 2))) (.mul (.mul (.mul (.num 34020) ak003x541) (.pow ak003x551 5)) ak003x558)
private def ak003x1327 : E := .add (.add (.mul (.pow (.var 0) 2) ak003x1290) (.mul ak003x36 (.mul (.mul (.mul (.num 147) (.pow ak003x541 2)) (.divR ak003x575)) ak003x551))) (.mul (.pow (.var 1) 2) (.add ak003x1321 (.mul (.mul (.num 162) (.pow ak003x551 3)) (.pow ak003x558 2))))
private def ak003x1331 : E := .mul ak003x460 ak003x1165
private def ak003x1335 : E := .mul ak003x490 ak003x1165
private def ak003x1337 : E := .add (.add (.mul ak003x508 ak003x1160) ak003x1335) ak003x1331
private def ak003x1340 : E := .mul ak003x508 ak003x1165
private def ak003x1343 : E := .add (.add ak003x1340 ak003x1335) (.mul ak003x460 ak003x1178)
private def ak003x1346 : E := .mul (.add (.add (.mul ak003x508 (.add (.add (.mul ak003x508 ak003x1155) (.mul ak003x490 ak003x1160)) ak003x1331)) (.mul ak003x490 ak003x1337)) (.mul ak003x460 ak003x1343)) ak003x508
private def ak003x1356 : E := .add (.add ak003x1340 (.mul ak003x490 ak003x1191)) ak003x1331
private def ak003x1359 : E := .mul (.add (.add (.mul ak003x508 ak003x1337) (.mul ak003x490 (.add (.add ak003x1340 (.mul ak003x490 ak003x1187)) (.mul ak003x460 ak003x1191)))) (.mul ak003x460 ak003x1356)) ak003x490
private def ak003x1370 : E := .mul (.add (.add (.mul ak003x508 ak003x1343) (.mul ak003x490 ak003x1356)) (.mul ak003x460 (.add (.add (.mul ak003x508 ak003x1178) ak003x1335) (.mul ak003x460 ak003x1209)))) ak003x460
private def ak003x1372 : E := .mul (.num 1) (.add (.add ak003x1346 ak003x1359) ak003x1370)
private def ak003x1390 : E := .sub (.sub (.mul (.neg (.num 7)) (.pow ak003x541 6)) (.mul (.mul (.num 5988) (.pow ak003x541 4)) (.pow ak003x551 3))) (.mul (.mul (.mul (.num 134) (.pow ak003x541 3)) ak003x551) ak003x558)
private def ak003x1402 : E := .add (.add (.sub ak003x1390 (.mul (.mul (.num 29808) (.pow ak003x541 2)) (.pow ak003x551 6))) (.mul (.mul (.mul (.num 2376) ak003x541) (.pow ak003x551 4)) ak003x558)) (.mul (.mul (.num 36) (.pow ak003x551 2)) (.pow ak003x558 2))
private def ak003x1404 : E := .add (.mul (.pow (.var 0) 3) (.sub (.mul (.mul (.neg (.num 7)) (.pow ak003x541 2)) (.divR ak003x575)) (.mul (.mul (.num 36) (.divR ak003x575)) (.pow ak003x551 3)))) (.mul ak003x1030 ak003x1402)
private def ak003x1415 : E := .add (.add (.mul (.mul (.neg (.num 7)) (.pow ak003x541 3)) (.divR ak003x575)) (.mul (.mul (.mul (.num 2322) ak003x541) (.divR ak003x575)) (.pow ak003x551 3))) (.mul (.mul (.mul (.num 27) (.divR ak003x575)) ak003x551) ak003x558)
private def ak003x1428 : E := .add (.add (.mul (.neg (.num 7)) (.pow ak003x541 7)) (.mul (.mul (.num 62415) (.pow ak003x541 5)) (.pow ak003x551 3))) (.mul (.mul (.mul (.num 189) (.pow ak003x541 4)) ak003x551) ak003x558)
private def ak003x1442 : E := .sub (.sub (.sub ak003x1428 (.mul (.mul (.num 731916) (.pow ak003x541 3)) (.pow ak003x551 6))) (.mul (.mul (.mul (.num 101412) (.pow ak003x541 2)) (.pow ak003x551 4)) ak003x558)) (.mul (.mul (.num 524880) ak003x541) (.pow ak003x551 9))
private def ak003x1454 : E := .sub (.sub (.sub ak003x1442 (.mul (.mul (.mul (.num 2781) ak003x541) (.pow ak003x551 2)) (.pow ak003x558 2))) (.mul (.mul (.num 34992) (.pow ak003x551 7)) ak003x558)) (.mul (.num 18) (.pow ak003x558 3))
private def ak003x1456 : E := .add (.add ak003x1404 (.mul ak003x1051 ak003x1415)) (.mul (.pow (.var 1) 3) ak003x1454)
private def ak003x1459 : E := .mul ak003x616 ak003x460
private def ak003x1464 : E := .mul ak003x616 ak003x490
private def ak003x1465 : E := .mul ak003x628 ak003x460
private def ak003x1468 : E := .mul ak003x1459 ak003x460
private def ak003x1471 : E := .add (.mul (.add (.mul ak003x616 ak003x508) (.mul (.num 2) (.add (.mul ak003x619 ak003x490) ak003x1459))) ak003x508) (.mul (.num 3) (.add (.mul (.add ak003x1464 ak003x1465) ak003x490) ak003x1468))
private def ak003x1473 : E := .mul ak003x637 ak003x460
private def ak003x1476 : E := .mul ak003x1473 ak003x460
private def ak003x1484 : E := .add (.mul ak003x1471 ak003x508) (.mul (.num 2) (.add (.mul (.add (.mul (.add ak003x1464 ak003x1473) ak003x490) ak003x1476) ak003x490) (.mul (.mul (.mul ak003x619 ak003x460) ak003x460) ak003x460)))
private def ak003x1497 : E := .add (.mul (.add (.mul (.add (.mul (.add ak003x1464 (.mul ak003x651 ak003x460)) ak003x490) ak003x1476) ak003x490) (.mul (.mul ak003x1465 ak003x460) ak003x460)) ak003x490) (.mul (.mul ak003x1468 ak003x460) ak003x460)
private def ak003x1499 : E := .mul (.num 1) (.add (.mul ak003x1484 ak003x508) ak003x1497)
private def ak003x1509 : E := .add (.add (.mul (.mul (.num 237) (.pow ak003x541 4)) (.pow ak003x551 2)) (.mul (.mul (.num 3) (.pow ak003x541 3)) ak003x558)) (.mul (.mul (.num 1908) (.pow ak003x541 2)) (.pow ak003x551 5))
private def ak003x1520 : E := .sub (.add (.add ak003x1509 (.mul (.mul (.mul (.num 24) ak003x541) (.pow ak003x551 3)) ak003x558)) (.mul (.num 3888) (.pow ak003x551 8))) (.mul (.mul (.num 3) ak003x551) (.pow ak003x558 2))
private def ak003x1531 : E := .add (.mul (.pow (.var 0) 4) ak003x1520) (.mul (.mul (.mul (.num 2) (.pow (.var 0) 3)) (.var 1)) (.sub (.mul (.mul (.mul (.num 258) ak003x541) (.divR ak003x575)) (.pow ak003x551 2)) (.mul (.divR ak003x575) ak003x558)))
private def ak003x1543 : E := .sub (.sub (.mul (.mul (.num 1411) (.pow ak003x541 5)) (.pow ak003x551 2)) (.mul (.mul (.num 8) (.pow ak003x541 4)) ak003x558)) (.mul (.mul (.num 105948) (.pow ak003x541 3)) (.pow ak003x551 5))
private def ak003x1553 : E := .sub (.sub (.sub ak003x1543 (.mul (.mul (.mul (.num 5688) (.pow ak003x541 2)) (.pow ak003x551 3)) ak003x558)) (.mul (.mul (.num 501552) ak003x541) (.pow ak003x551 8))) ak003x1244
private def ak003x1572 : E := .add (.sub (.mul (.mul (.mul (.num 3933) (.pow ak003x541 2)) (.divR ak003x575)) (.pow ak003x551 2)) (.mul (.mul (.mul (.num 15) ak003x541) (.divR ak003x575)) ak003x558)) (.mul (.mul (.num 4860) (.divR ak003x575)) (.pow ak003x551 5))
private def ak003x1574 : E := .add (.add ak003x1531 (.mul (.mul ak003x1029 (.pow (.var 1) 2)) (.add ak003x1553 (.mul (.mul (.num 3888) (.pow ak003x551 6)) ak003x558)))) (.mul (.mul ak003x35 (.pow (.var 1) 3)) ak003x1572)
private def ak003x1585 : E := .add (.sub (.mul (.mul (.num 3912) (.pow ak003x541 6)) (.pow ak003x551 2)) (.mul (.mul (.num 11) (.pow ak003x541 5)) ak003x558)) (.mul (.mul (.num 11398887) (.pow ak003x541 4)) (.pow ak003x551 5))
private def ak003x1599 : E := .add (.sub (.add ak003x1585 (.mul (.mul (.mul (.num 191349) (.pow ak003x541 3)) (.pow ak003x551 3)) ak003x558)) (.mul (.mul (.num 20951460) (.pow ak003x541 2)) (.pow ak003x551 8))) (.mul (.mul (.mul (.num 72) (.pow ak003x541 2)) ak003x551) (.pow ak003x558 2))
private def ak003x1612 : E := .sub (.sub (.sub ak003x1599 (.mul (.mul (.mul (.num 367416) ak003x541) (.pow ak003x551 6)) ak003x558)) (.mul (.num 6613488) (.pow ak003x551 11))) (.mul (.mul (.num 2673) (.pow ak003x551 4)) (.pow ak003x558 2))
private def ak003x1614 : E := .add ak003x1574 (.mul (.pow (.var 1) 4) ak003x1612)
private def ak003x1621 : E := .mul ak003x616 (.var 1)
private def ak003x1622 : E := .mul ak003x628 (.var 2)
private def ak003x1625 : E := .mul ak003x617 (.var 2)
private def ak003x1628 : E := .add (.mul (.add (.mul ak003x616 (.var 0)) (.mul (.num 2) (.add (.mul ak003x619 (.var 1)) ak003x617))) (.var 0)) (.mul (.num 3) (.add (.mul (.add ak003x1621 ak003x1622) (.var 1)) ak003x1625))
private def ak003x1630 : E := .mul ak003x637 (.var 2)
private def ak003x1633 : E := .mul ak003x1630 (.var 2)
private def ak003x1641 : E := .add (.mul ak003x1628 (.var 0)) (.mul (.num 2) (.add (.mul (.add (.mul (.add ak003x1621 ak003x1630) (.var 1)) ak003x1633) (.var 1)) (.mul (.mul (.mul ak003x619 (.var 2)) (.var 2)) (.var 2))))
private def ak003x1654 : E := .add (.mul (.add (.mul (.add (.mul (.add ak003x1621 (.mul ak003x651 (.var 2))) (.var 1)) ak003x1633) (.var 1)) (.mul (.mul ak003x1622 (.var 2)) (.var 2))) (.var 1)) (.mul (.mul ak003x1625 (.var 2)) (.var 2))
private def ak003x1656 : E := .mul (.num 1) (.add (.mul ak003x1641 (.var 0)) ak003x1654)
private def ak003x1658 : E := .mul (.var 1) ak003x619
private def ak003x1660 : E := .add (.add (.mul (.var 0) ak003x628) ak003x1658) ak003x678
private def ak003x1663 : E := .mul (.var 1) ak003x616
private def ak003x1664 : E := .add (.mul (.var 0) ak003x619) ak003x1663
private def ak003x1665 : E := .add ak003x1664 ak003x678
private def ak003x1668 : E := .mul (.var 0) ak003x616
private def ak003x1669 : E := .add ak003x1668 ak003x1663
private def ak003x1670 : E := .add ak003x1669 ak003x678
private def ak003x1671 : E := .mul (.var 2) ak003x1670
private def ak003x1672 : E := .add (.add (.mul (.var 0) ak003x1660) (.mul (.var 1) ak003x1665)) ak003x1671
private def ak003x1675 : E := .mul (.var 1) ak003x1670
private def ak003x1677 : E := .add (.add (.mul (.var 0) ak003x1665) ak003x1675) ak003x1671
private def ak003x1680 : E := .mul (.var 0) ak003x1670
private def ak003x1682 : E := .add ak003x1669 ak003x672
private def ak003x1684 : E := .add (.add ak003x1680 ak003x1675) (.mul (.var 2) ak003x1682)
private def ak003x1686 : E := .add (.add (.mul (.var 0) ak003x1672) (.mul (.var 1) ak003x1677)) (.mul (.var 2) ak003x1684)
private def ak003x1691 : E := .add (.add ak003x1668 (.mul (.var 1) ak003x628)) ak003x672
private def ak003x1695 : E := .add (.add ak003x1668 ak003x1658) ak003x678
private def ak003x1697 : E := .add (.add ak003x1680 (.mul (.var 1) ak003x1691)) (.mul (.var 2) ak003x1695)
private def ak003x1702 : E := .add (.add ak003x1680 (.mul (.var 1) ak003x1695)) ak003x1671
private def ak003x1704 : E := .add (.add (.mul (.var 0) ak003x1677) (.mul (.var 1) ak003x1697)) (.mul (.var 2) ak003x1702)
private def ak003x1712 : E := .add ak003x1664 ak003x666
private def ak003x1714 : E := .add (.add (.mul (.var 0) ak003x1682) ak003x1675) (.mul (.var 2) ak003x1712)
private def ak003x1716 : E := .add (.add (.mul (.var 0) ak003x1684) (.mul (.var 1) ak003x1702)) (.mul (.var 2) ak003x1714)
private def ak003x1719 : E := .mul (.num 1) (.add (.add (.mul ak003x1686 ak003x595) (.mul ak003x1704 ak003x582)) (.mul ak003x1716 ak003x587))
private def ak003x1725 : E := .mul (.num 1) (.add (.add (.mul ak003x1686 ak003x118) (.mul ak003x1704 ak003x107)) (.mul ak003x1716 ak003x83))
private def ak003x1728 : E := .sub (.mul (.mul (.neg (.num 126)) ak003x152) (.pow ak003x166 2)) ak003x204
private def ak003x1733 : E := .add (.add (.mul ak003x595 ak003x1672) (.mul ak003x582 ak003x1677)) (.mul ak003x587 ak003x1684)
private def ak003x1739 : E := .add (.add (.mul ak003x595 ak003x1677) (.mul ak003x582 ak003x1697)) (.mul ak003x587 ak003x1702)
private def ak003x1746 : E := .add (.add (.mul ak003x595 ak003x1684) (.mul ak003x582 ak003x1702)) (.mul ak003x587 ak003x1714)
private def ak003x1749 : E := .mul (.num 1) (.add (.add (.mul ak003x1733 ak003x595) (.mul ak003x1739 ak003x582)) (.mul ak003x1746 ak003x587))
private def ak003x1752 : E := .add (.pow ak003x152 3) (.mul (.mul (.num 2) ak003x166) ak003x204)
private def ak003x1758 : E := .mul (.num 1) (.add (.add (.mul ak003x1733 ak003x118) (.mul ak003x1739 ak003x107)) (.mul ak003x1746 ak003x83))
private def ak003x1771 : E := .add (.mul (.add (.add (.mul ak003x118 ak003x1672) (.mul ak003x107 ak003x1677)) (.mul ak003x83 ak003x1684)) ak003x118) (.mul (.add (.add (.mul ak003x118 ak003x1677) (.mul ak003x107 ak003x1697)) (.mul ak003x83 ak003x1702)) ak003x107)
private def ak003x1779 : E := .mul (.num 1) (.add ak003x1771 (.mul (.add (.add (.mul ak003x118 ak003x1684) (.mul ak003x107 ak003x1702)) (.mul ak003x83 ak003x1714)) ak003x83))
private def ak003x1788 : E := .sub (.add (.add (.pow ak003x152 4) (.mul (.mul (.num 7524) (.pow ak003x152 2)) (.pow ak003x166 3))) (.mul (.mul (.mul (.num 93) ak003x152) ak003x166) ak003x204)) (.mul (.num 1944) (.pow ak003x166 6))
private def ak003x1792 : E := .mul ak003x587 ak003x1670
private def ak003x1793 : E := .add (.add (.mul ak003x595 ak003x1660) (.mul ak003x582 ak003x1665)) ak003x1792
private def ak003x1796 : E := .mul ak003x582 ak003x1670
private def ak003x1798 : E := .add (.add (.mul ak003x595 ak003x1665) ak003x1796) ak003x1792
private def ak003x1801 : E := .mul ak003x595 ak003x1670
private def ak003x1804 : E := .add (.add ak003x1801 ak003x1796) (.mul ak003x587 ak003x1682)
private def ak003x1806 : E := .add (.add (.mul ak003x595 ak003x1793) (.mul ak003x582 ak003x1798)) (.mul ak003x587 ak003x1804)
private def ak003x1812 : E := .add (.add ak003x1801 (.mul ak003x582 ak003x1691)) (.mul ak003x587 ak003x1695)
private def ak003x1817 : E := .add (.add ak003x1801 (.mul ak003x582 ak003x1695)) ak003x1792
private def ak003x1819 : E := .add (.add (.mul ak003x595 ak003x1798) (.mul ak003x582 ak003x1812)) (.mul ak003x587 ak003x1817)
private def ak003x1828 : E := .add (.add (.mul ak003x595 ak003x1682) ak003x1796) (.mul ak003x587 ak003x1712)
private def ak003x1830 : E := .add (.add (.mul ak003x595 ak003x1804) (.mul ak003x582 ak003x1817)) (.mul ak003x587 ak003x1828)
private def ak003x1833 : E := .mul (.num 1) (.add (.add (.mul ak003x1806 ak003x595) (.mul ak003x1819 ak003x582)) (.mul ak003x1830 ak003x587))
private def ak003x1835 : E := .mul (.mul (.neg (.num 4)) ak003x142) ak003x166
private def ak003x1841 : E := .mul (.num 1) (.add (.add (.mul ak003x1806 ak003x118) (.mul ak003x1819 ak003x107)) (.mul ak003x1830 ak003x83))
private def ak003x1850 : E := .sub (.add (.mul (.mul (.neg (.num 41)) (.pow ak003x152 4)) ak003x166) (.mul (.mul (.num 828) (.pow ak003x152 2)) (.pow ak003x166 4))) (.mul (.mul (.mul (.num 12) ak003x152) (.pow ak003x166 2)) ak003x204)
private def ak003x1853 : E := .add (.add ak003x1850 ak003x192) (.pow ak003x204 2)
private def ak003x1866 : E := .add (.mul (.add (.add (.mul ak003x118 ak003x1793) (.mul ak003x107 ak003x1798)) (.mul ak003x83 ak003x1804)) ak003x118) (.mul (.add (.add (.mul ak003x118 ak003x1798) (.mul ak003x107 ak003x1812)) (.mul ak003x83 ak003x1817)) ak003x107)
private def ak003x1874 : E := .mul (.num 1) (.add ak003x1866 (.mul (.add (.add (.mul ak003x118 ak003x1804) (.mul ak003x107 ak003x1817)) (.mul ak003x83 ak003x1828)) ak003x83))
private def ak003x1877 : E := .mul (.mul (.mul (.neg (.num 78)) ak003x152) ak003x142) ak003x166
private def ak003x1881 : E := .mul ak003x83 ak003x1670
private def ak003x1885 : E := .mul ak003x107 ak003x1670
private def ak003x1887 : E := .add (.add (.mul ak003x118 ak003x1665) ak003x1885) ak003x1881
private def ak003x1890 : E := .mul ak003x118 ak003x1670
private def ak003x1893 : E := .add (.add ak003x1890 ak003x1885) (.mul ak003x83 ak003x1682)
private def ak003x1896 : E := .mul (.add (.add (.mul ak003x118 (.add (.add (.mul ak003x118 ak003x1660) (.mul ak003x107 ak003x1665)) ak003x1881)) (.mul ak003x107 ak003x1887)) (.mul ak003x83 ak003x1893)) ak003x118
private def ak003x1906 : E := .add (.add ak003x1890 (.mul ak003x107 ak003x1695)) ak003x1881
private def ak003x1909 : E := .mul (.add (.add (.mul ak003x118 ak003x1887) (.mul ak003x107 (.add (.add ak003x1890 (.mul ak003x107 ak003x1691)) (.mul ak003x83 ak003x1695)))) (.mul ak003x83 ak003x1906)) ak003x107
private def ak003x1920 : E := .mul (.add (.add (.mul ak003x118 ak003x1893) (.mul ak003x107 ak003x1906)) (.mul ak003x83 (.add (.add (.mul ak003x118 ak003x1682) ak003x1885) (.mul ak003x83 ak003x1712)))) ak003x83
private def ak003x1922 : E := .mul (.num 1) (.add (.add ak003x1896 ak003x1909) ak003x1920)
private def ak003x1931 : E := .sub (.sub (.mul (.mul (.neg (.num 115)) (.pow ak003x152 5)) ak003x166) (.mul (.mul (.num 428976) (.pow ak003x152 3)) (.pow ak003x166 4))) (.mul (.mul (.mul (.num 6570) (.pow ak003x152 2)) (.pow ak003x166 2)) ak003x204)
private def ak003x1940 : E := .add (.sub (.add ak003x1931 (.mul (.mul (.num 326592) ak003x152) (.pow ak003x166 7))) (.mul (.mul (.num 3) ak003x152) (.pow ak003x204 2))) (.mul (.mul (.num 1944) (.pow ak003x166 5)) ak003x204)
private def ak003x1943 : E := .mul ak003x616 ak003x587
private def ak003x1948 : E := .mul ak003x616 ak003x582
private def ak003x1949 : E := .mul ak003x628 ak003x587
private def ak003x1952 : E := .mul ak003x1943 ak003x587
private def ak003x1955 : E := .add (.mul (.add (.mul ak003x616 ak003x595) (.mul (.num 2) (.add (.mul ak003x619 ak003x582) ak003x1943))) ak003x595) (.mul (.num 3) (.add (.mul (.add ak003x1948 ak003x1949) ak003x582) ak003x1952))
private def ak003x1957 : E := .mul ak003x637 ak003x587
private def ak003x1960 : E := .mul ak003x1957 ak003x587
private def ak003x1968 : E := .add (.mul ak003x1955 ak003x595) (.mul (.num 2) (.add (.mul (.add (.mul (.add ak003x1948 ak003x1957) ak003x582) ak003x1960) ak003x582) (.mul (.mul (.mul ak003x619 ak003x587) ak003x587) ak003x587)))
private def ak003x1981 : E := .add (.mul (.add (.mul (.add (.mul (.add ak003x1948 (.mul ak003x651 ak003x587)) ak003x582) ak003x1960) ak003x582) (.mul (.mul ak003x1949 ak003x587) ak003x587)) ak003x582) (.mul (.mul ak003x1952 ak003x587) ak003x587)
private def ak003x1983 : E := .mul (.num 1) (.add (.mul ak003x1968 ak003x595) ak003x1981)
private def ak003x1991 : E := .add (.add (.mul (.mul (.num 237) (.pow ak003x152 4)) (.pow ak003x166 2)) (.mul (.mul (.num 3) (.pow ak003x152 3)) ak003x204)) (.mul (.mul (.num 1908) (.pow ak003x152 2)) (.pow ak003x166 5))
private def ak003x2001 : E := .sub (.add (.add ak003x1991 (.mul (.mul (.mul (.num 24) ak003x152) (.pow ak003x166 3)) ak003x204)) (.mul (.num 3888) (.pow ak003x166 8))) (.mul (.mul (.num 3) ak003x166) (.pow ak003x204 2))
private def ak003x2003 : E := .mul ak003x582 ak003x619
private def ak003x2005 : E := .mul ak003x587 ak003x616
private def ak003x2006 : E := .add (.add (.mul ak003x595 ak003x628) ak003x2003) ak003x2005
private def ak003x2009 : E := .mul ak003x582 ak003x616
private def ak003x2010 : E := .add (.mul ak003x595 ak003x619) ak003x2009
private def ak003x2011 : E := .add ak003x2010 ak003x2005
private def ak003x2014 : E := .mul ak003x595 ak003x616
private def ak003x2015 : E := .add ak003x2014 ak003x2009
private def ak003x2016 : E := .add ak003x2015 ak003x2005
private def ak003x2017 : E := .mul ak003x587 ak003x2016
private def ak003x2018 : E := .add (.add (.mul ak003x595 ak003x2006) (.mul ak003x582 ak003x2011)) ak003x2017
private def ak003x2021 : E := .mul ak003x582 ak003x2016
private def ak003x2023 : E := .add (.add (.mul ak003x595 ak003x2011) ak003x2021) ak003x2017
private def ak003x2026 : E := .mul ak003x595 ak003x2016
private def ak003x2028 : E := .mul ak003x587 ak003x619
private def ak003x2029 : E := .add ak003x2015 ak003x2028
private def ak003x2031 : E := .add (.add ak003x2026 ak003x2021) (.mul ak003x587 ak003x2029)
private def ak003x2038 : E := .add (.add ak003x2014 (.mul ak003x582 ak003x628)) ak003x2028
private def ak003x2042 : E := .add (.add ak003x2014 ak003x2003) ak003x2005
private def ak003x2044 : E := .add (.add ak003x2026 (.mul ak003x582 ak003x2038)) (.mul ak003x587 ak003x2042)
private def ak003x2049 : E := .add (.add ak003x2026 (.mul ak003x582 ak003x2042)) ak003x2017
private def ak003x2053 : E := .add (.mul (.add (.add (.mul ak003x595 ak003x2018) (.mul ak003x582 ak003x2023)) (.mul ak003x587 ak003x2031)) ak003x118) (.mul (.add (.add (.mul ak003x595 ak003x2023) (.mul ak003x582 ak003x2044)) (.mul ak003x587 ak003x2049)) ak003x107)
private def ak003x2060 : E := .add ak003x2010 (.mul ak003x587 ak003x628)
private def ak003x2062 : E := .add (.add (.mul ak003x595 ak003x2029) ak003x2021) (.mul ak003x587 ak003x2060)
private def ak003x2067 : E := .mul (.num 1) (.add ak003x2053 (.mul (.add (.add (.mul ak003x595 ak003x2031) (.mul ak003x582 ak003x2049)) (.mul ak003x587 ak003x2062)) ak003x83))
private def ak003x2072 : E := .sub (.mul (.mul (.mul (.num 258) ak003x152) ak003x142) (.pow ak003x166 2)) (.mul ak003x142 ak003x204)
private def ak003x2085 : E := .add (.mul (.add (.add (.mul ak003x118 ak003x2018) (.mul ak003x107 ak003x2023)) (.mul ak003x83 ak003x2031)) ak003x118) (.mul (.add (.add (.mul ak003x118 ak003x2023) (.mul ak003x107 ak003x2044)) (.mul ak003x83 ak003x2049)) ak003x107)
private def ak003x2093 : E := .mul (.num 1) (.add ak003x2085 (.mul (.add (.add (.mul ak003x118 ak003x2031) (.mul ak003x107 ak003x2049)) (.mul ak003x83 ak003x2062)) ak003x83))
private def ak003x2101 : E := .sub (.sub (.mul (.mul (.num 1411) (.pow ak003x152 5)) (.pow ak003x166 2)) (.mul (.mul (.num 8) (.pow ak003x152 4)) ak003x204)) (.mul (.mul (.num 105948) (.pow ak003x152 3)) (.pow ak003x166 5))
private def ak003x2112 : E := .sub (.sub (.sub ak003x2101 (.mul (.mul (.mul (.num 5688) (.pow ak003x152 2)) (.pow ak003x166 3)) ak003x204)) (.mul (.mul (.num 501552) ak003x152) (.pow ak003x166 8))) (.mul (.mul (.mul (.num 135) ak003x152) ak003x166) (.pow ak003x204 2))
private def ak003x2115 : E := .add ak003x2112 (.mul (.mul (.num 3888) (.pow ak003x166 6)) ak003x204)
private def ak003x2119 : E := .mul ak003x83 ak003x2016
private def ak003x2123 : E := .mul ak003x107 ak003x2016
private def ak003x2125 : E := .add (.add (.mul ak003x118 ak003x2011) ak003x2123) ak003x2119
private def ak003x2128 : E := .mul ak003x118 ak003x2016
private def ak003x2131 : E := .add (.add ak003x2128 ak003x2123) (.mul ak003x83 ak003x2029)
private def ak003x2134 : E := .mul (.add (.add (.mul ak003x118 (.add (.add (.mul ak003x118 ak003x2006) (.mul ak003x107 ak003x2011)) ak003x2119)) (.mul ak003x107 ak003x2125)) (.mul ak003x83 ak003x2131)) ak003x118
private def ak003x2144 : E := .add (.add ak003x2128 (.mul ak003x107 ak003x2042)) ak003x2119
private def ak003x2147 : E := .mul (.add (.add (.mul ak003x118 ak003x2125) (.mul ak003x107 (.add (.add ak003x2128 (.mul ak003x107 ak003x2038)) (.mul ak003x83 ak003x2042)))) (.mul ak003x83 ak003x2144)) ak003x107
private def ak003x2158 : E := .mul (.add (.add (.mul ak003x118 ak003x2131) (.mul ak003x107 ak003x2144)) (.mul ak003x83 (.add (.add (.mul ak003x118 ak003x2029) ak003x2123) (.mul ak003x83 ak003x2060)))) ak003x83
private def ak003x2160 : E := .mul (.num 1) (.add (.add ak003x2134 ak003x2147) ak003x2158)
private def ak003x2170 : E := .add (.sub (.mul (.mul (.mul (.num 3933) (.pow ak003x152 2)) ak003x142) (.pow ak003x166 2)) (.mul (.mul (.mul (.num 15) ak003x152) ak003x142) ak003x204)) (.mul (.mul (.num 4860) ak003x142) (.pow ak003x166 5))
private def ak003x2173 : E := .mul ak003x616 ak003x83
private def ak003x2178 : E := .mul ak003x616 ak003x107
private def ak003x2179 : E := .mul ak003x628 ak003x83
private def ak003x2182 : E := .mul ak003x2173 ak003x83
private def ak003x2185 : E := .add (.mul (.add (.mul ak003x616 ak003x118) (.mul (.num 2) (.add (.mul ak003x619 ak003x107) ak003x2173))) ak003x118) (.mul (.num 3) (.add (.mul (.add ak003x2178 ak003x2179) ak003x107) ak003x2182))
private def ak003x2187 : E := .mul ak003x637 ak003x83
private def ak003x2190 : E := .mul ak003x2187 ak003x83
private def ak003x2198 : E := .add (.mul ak003x2185 ak003x118) (.mul (.num 2) (.add (.mul (.add (.mul (.add ak003x2178 ak003x2187) ak003x107) ak003x2190) ak003x107) (.mul (.mul (.mul ak003x619 ak003x83) ak003x83) ak003x83)))
private def ak003x2211 : E := .add (.mul (.add (.mul (.add (.mul (.add ak003x2178 (.mul ak003x651 ak003x83)) ak003x107) ak003x2190) ak003x107) (.mul (.mul ak003x2179 ak003x83) ak003x83)) ak003x107) (.mul (.mul ak003x2182 ak003x83) ak003x83)
private def ak003x2213 : E := .mul (.num 1) (.add (.mul ak003x2198 ak003x118) ak003x2211)
private def ak003x2222 : E := .add (.sub (.mul (.mul (.num 3912) (.pow ak003x152 6)) (.pow ak003x166 2)) (.mul (.mul (.num 11) (.pow ak003x152 5)) ak003x204)) (.mul (.mul (.num 11398887) (.pow ak003x152 4)) (.pow ak003x166 5))
private def ak003x2233 : E := .add (.sub (.add ak003x2222 (.mul (.mul (.mul (.num 191349) (.pow ak003x152 3)) (.pow ak003x166 3)) ak003x204)) (.mul (.mul (.num 20951460) (.pow ak003x152 2)) (.pow ak003x166 8))) (.mul (.mul (.mul (.num 72) (.pow ak003x152 2)) ak003x166) (.pow ak003x204 2))
private def ak003x2243 : E := .sub (.sub (.sub ak003x2233 (.mul (.mul (.mul (.num 367416) ak003x152) (.pow ak003x166 6)) ak003x204)) (.mul (.num 6613488) (.pow ak003x166 11))) (.mul (.mul (.num 2673) (.pow ak003x166 4)) (.pow ak003x204 2))
end OAI.NumberTheory.Beal.Klein.Pack

-- OAI.NumberTheory.Beal.Klein.PhysicalFrames
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Phys
open Pack
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem syzygy (v : Vec ℝ) :
    (j v)^2 = InvData.rhs (q v) (h v) (t v) := by
  exact (E.equal (ternary 42 80) (env (vec v)) ak003x143 ak003x209 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem hom (s : ℝ) (v : Vec ℝ) :
    invs (v.scale s) = ⟨s^4 * q v, s^6 * h v, s^14 * t v, s^21 * j v⟩ := by
  exact (InvData.ext
    (E.equal (⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩) (env (vec v ++ [s])) ak003x223 ak003x225 (by decide +kernel))
    (E.equal (⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩) (env (vec v ++ [s])) ak003x240 ak003x242 (by decide +kernel))
    (E.equal (⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩) (env (vec v ++ [s])) ak003x317 ak003x319 (by decide +kernel))
    (E.equal (⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩) (env (vec v ++ [s])) ak003x379 ak003x381 (by decide +kernel)))
private def mainPlan (d : ℕ) : Plan :=
  ⟨[deg d, skip [1], deg 44, deg 44, skip [3,0,1,1]], 2^80⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem mainVol (v : Vec ℝ) (r s : ℝ) :
    (mainBasis v r s).vol = r * (invs v).m + s * j v := by
  exact (E.equal (mainPlan 1) (env (r :: s :: vec v)) ak003x532 ak003x578 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem sideVol (v : Vec ℝ) :
    (sideBasis v).vol = (invs v).n := by
  exact (E.equal (ternary 20 64) (env (vec v)) ak003x605 ak003x615 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem mainModel (v : Vec ℝ) (r s : ℝ) :
    Model (mainBasis v r s) 1 ((invs v).mainForm r s) := by
  exact (Form.ext
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x665 ak003x551 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x731 ak003x733 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x739 ak003x746 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x767 ak003x769 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x775 ak003x784 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x805 ak003x825 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x870 ak003x884 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x890 ak003x914 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x935 ak003x978 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x1023 ak003x1083 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x1126 ak003x1150 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x1216 ak003x1247 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x1268 ak003x1327 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x1372 ak003x1456 (by decide +kernel))
    (E.equal (mainPlan 4) (env (r :: s :: vec v)) ak003x1499 ak003x1614 (by decide +kernel)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem sideModel (v : Vec ℝ) :
    Model (sideBasis v) 1 (invs v).sideForm := by
  exact (Form.ext
    (E.equal (ternary 44 80) (env (vec v)) ak003x1656 ak003x166 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1719 ak003x616 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1725 ak003x1728 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1749 ak003x1752 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1758 ak003x142 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1779 ak003x1788 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1833 ak003x1835 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1841 ak003x1853 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1874 ak003x1877 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1922 ak003x1940 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x1983 ak003x2001 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x2067 ak003x2072 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x2093 ak003x2115 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x2160 ak003x2170 (by decide +kernel))
    (E.equal (ternary 44 80) (env (vec v)) ak003x2213 ak003x2243 (by decide +kernel)))
end OAI.NumberTheory.Beal.Klein.Phys
end
end
