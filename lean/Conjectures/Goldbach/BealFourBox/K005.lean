import Mathlib
import Conjectures.Goldbach.BealFourBox.K002
import Conjectures.Goldbach.BealFourBox.K004
import Conjectures.Goldbach.BealFourBox.K011

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

namespace OAI.NumberTheory.Beal.Klein.Pack
private def ak005x23 : E := .add (.mul (.add (.add (.mul (.var 9) (.var 0)) (.mul (.var 10) (.var 3))) (.mul (.var 11) (.var 6))) (.var 18)) (.mul (.add (.add (.mul (.var 12) (.var 0)) (.mul (.var 13) (.var 3))) (.mul (.var 14) (.var 6))) (.var 19))
private def ak005x36 : E := .mul (.var 9) (.var 1)
private def ak005x52 : E := .add (.mul (.add (.add ak005x36 (.mul (.var 10) (.var 4))) (.mul (.var 11) (.var 7))) (.var 21)) (.mul (.add (.add (.mul (.var 12) (.var 1)) (.mul (.var 13) (.var 4))) (.mul (.var 14) (.var 7))) (.var 22))
private def ak005x61 : E := .add (.add ak005x23 (.mul (.add (.add (.mul (.var 15) (.var 0)) (.mul (.var 16) (.var 3))) (.mul (.var 17) (.var 6))) (.var 20))) (.add ak005x52 (.mul (.add (.add (.mul (.var 15) (.var 1)) (.mul (.var 16) (.var 4))) (.mul (.var 17) (.var 7))) (.var 23)))
private def ak005x72 : E := .mul (.var 12) (.var 2)
private def ak005x79 : E := .add (.mul (.add (.add (.mul (.var 9) (.var 2)) (.mul (.var 10) (.var 5))) (.mul (.var 11) (.var 8))) (.var 24)) (.mul (.add (.add ak005x72 (.mul (.var 13) (.var 5))) (.mul (.var 14) (.var 8))) (.var 25))
private def ak005x88 : E := .add ak005x61 (.add ak005x79 (.mul (.add (.add (.mul (.var 15) (.var 2)) (.mul (.var 16) (.var 5))) (.mul (.var 17) (.var 8))) (.var 26)))
private def ak005x101 : E := .add (.mul (.var 0) (.add (.add (.mul (.var 18) (.var 9)) (.mul (.var 19) (.var 12))) (.mul (.var 20) (.var 15)))) (.mul (.var 3) (.add (.add (.mul (.var 18) (.var 10)) (.mul (.var 19) (.var 13))) (.mul (.var 20) (.var 16))))
private def ak005x109 : E := .mul (.var 21) (.var 9)
private def ak005x110 : E := .mul (.var 22) (.var 12)
private def ak005x116 : E := .mul (.var 22) (.var 13)
private def ak005x128 : E := .add (.add (.mul (.var 1) (.add (.add ak005x109 ak005x110) (.mul (.var 23) (.var 15)))) (.mul (.var 4) (.add (.add (.mul (.var 21) (.var 10)) ak005x116) (.mul (.var 23) (.var 16))))) (.mul (.var 7) (.add (.add (.mul (.var 21) (.var 11)) (.mul (.var 22) (.var 14))) (.mul (.var 23) (.var 17))))
private def ak005x130 : E := .mul (.var 24) (.var 9)
private def ak005x131 : E := .mul (.var 25) (.var 12)
private def ak005x137 : E := .mul (.var 25) (.var 13)
private def ak005x149 : E := .add (.add (.mul (.var 2) (.add (.add ak005x130 ak005x131) (.mul (.var 26) (.var 15)))) (.mul (.var 5) (.add (.add (.mul (.var 24) (.var 10)) ak005x137) (.mul (.var 26) (.var 16))))) (.mul (.var 8) (.add (.add (.mul (.var 24) (.var 11)) (.mul (.var 25) (.var 14))) (.mul (.var 26) (.var 17))))
private def ak005x150 : E := .add (.add (.add ak005x101 (.mul (.var 6) (.add (.add (.mul (.var 18) (.var 11)) (.mul (.var 19) (.var 14))) (.mul (.var 20) (.var 17))))) ak005x128) ak005x149
private def ak005x158 : E := .mul (.var 1) (.var 22)
private def ak005x163 : E := .add (.mul (.var 9) (.add (.add (.mul (.var 0) (.var 18)) (.mul (.var 1) (.var 21))) (.mul (.var 2) (.var 24)))) (.mul (.var 12) (.add (.add (.mul (.var 0) (.var 19)) ak005x158) (.mul (.var 2) (.var 25))))
private def ak005x167 : E := .mul (.var 2) (.var 26)
private def ak005x183 : E := .add (.mul (.var 10) (.add (.add (.mul (.var 3) (.var 18)) (.mul (.var 4) (.var 21))) (.mul (.var 5) (.var 24)))) (.mul (.var 13) (.add (.add (.mul (.var 3) (.var 19)) (.mul (.var 4) (.var 22))) (.mul (.var 5) (.var 25))))
private def ak005x187 : E := .mul (.var 5) (.var 26)
private def ak005x191 : E := .add (.add ak005x163 (.mul (.var 15) (.add (.add (.mul (.var 0) (.var 20)) (.mul (.var 1) (.var 23))) ak005x167))) (.add ak005x183 (.mul (.var 16) (.add (.add (.mul (.var 3) (.var 20)) (.mul (.var 4) (.var 23))) ak005x187)))
private def ak005x204 : E := .add (.mul (.var 11) (.add (.add (.mul (.var 6) (.var 18)) (.mul (.var 7) (.var 21))) (.mul (.var 8) (.var 24)))) (.mul (.var 14) (.add (.add (.mul (.var 6) (.var 19)) (.mul (.var 7) (.var 22))) (.mul (.var 8) (.var 25))))
private def ak005x212 : E := .add ak005x191 (.add ak005x204 (.mul (.var 17) (.add (.add (.mul (.var 6) (.var 20)) (.mul (.var 7) (.var 23))) (.mul (.var 8) (.var 26)))))
private def ak005x223 : E := .mul (.num 2) (.var 4)
private def ak005x231 : E := .add (.mul (.add (.mul (.var 0) (.var 21)) (.mul (.num 2) (.add ak005x158 (.mul (.var 2) (.var 23))))) (.var 21)) (.mul (.num 3) (.add (.mul (.add (.mul (.var 3) (.var 22)) (.mul ak005x223 (.var 23))) (.var 22)) (.mul (.mul (.var 5) (.var 23)) (.var 23))))
private def ak005x234 : E := .mul (.num 3) (.var 7)
private def ak005x238 : E := .mul (.num 3) (.var 8)
private def ak005x246 : E := .add (.mul (.add (.mul (.add (.mul (.var 6) (.var 22)) (.mul ak005x234 (.var 23))) (.var 22)) (.mul (.mul ak005x238 (.var 23)) (.var 23))) (.var 22)) (.mul (.mul (.mul (.var 9) (.var 23)) (.var 23)) (.var 23))
private def ak005x251 : E := .mul (.num 2) (.var 11)
private def ak005x255 : E := .mul (.num 3) (.var 12)
private def ak005x260 : E := .mul (.num 2) (.var 13)
private def ak005x264 : E := .add (.mul (.add (.mul (.add (.mul (.var 10) (.var 22)) (.mul ak005x251 (.var 23))) (.var 22)) (.mul (.mul ak005x255 (.var 23)) (.var 23))) (.var 22)) (.mul (.mul (.mul ak005x260 (.var 23)) (.var 23)) (.var 23))
private def ak005x271 : E := .add (.mul (.add (.mul ak005x231 (.var 21)) (.mul (.num 2) ak005x246)) (.var 21)) (.add (.mul ak005x264 (.var 22)) (.mul (.mul (.mul (.mul (.var 14) (.var 23)) (.var 23)) (.var 23)) (.var 23)))
private def ak005x275 : E := .mul (.num 2) (.var 0)
private def ak005x280 : E := .add (.add (.mul (.var 21) ak005x275) (.mul (.var 22) (.var 1))) (.mul (.var 23) (.var 2))
private def ak005x286 : E := .add (.add (.mul (.var 21) (.var 1)) (.mul (.var 22) (.var 3))) (.mul (.var 23) (.var 4))
private def ak005x293 : E := .add (.add (.mul (.var 21) (.var 2)) (.mul (.var 22) (.var 4))) (.mul (.var 23) (.var 5))
private def ak005x295 : E := .add (.add (.mul (.var 21) ak005x280) (.mul (.var 22) ak005x286)) (.mul (.var 23) ak005x293)
private def ak005x302 : E := .add (.add (.mul (.var 21) (.var 3)) (.mul (.var 22) (.var 6))) (.mul (.var 23) (.var 7))
private def ak005x309 : E := .add (.add (.mul (.var 21) (.var 4)) (.mul (.var 22) (.var 7))) (.mul (.var 23) (.var 8))
private def ak005x311 : E := .add (.add (.mul (.var 21) ak005x286) (.mul (.var 22) ak005x302)) (.mul (.var 23) ak005x309)
private def ak005x321 : E := .add (.add (.mul (.var 21) (.var 5)) (.mul (.var 22) (.var 8))) (.mul (.var 23) (.var 9))
private def ak005x323 : E := .add (.add (.mul (.var 21) ak005x293) (.mul (.var 22) ak005x309)) (.mul (.var 23) ak005x321)
private def ak005x325 : E := .add (.add (.mul (.var 21) ak005x295) (.mul (.var 22) ak005x311)) (.mul (.var 23) ak005x323)
private def ak005x330 : E := .mul (.num 2) (.var 10)
private def ak005x334 : E := .add (.add (.mul (.var 21) (.var 6)) (.mul (.var 22) ak005x330)) (.mul (.var 23) (.var 11))
private def ak005x341 : E := .add (.add (.mul (.var 21) (.var 7)) (.mul (.var 22) (.var 11))) (.mul (.var 23) (.var 12))
private def ak005x343 : E := .add (.add (.mul (.var 21) ak005x302) (.mul (.var 22) ak005x334)) (.mul (.var 23) ak005x341)
private def ak005x352 : E := .add (.add (.mul (.var 21) (.var 8)) ak005x110) (.mul (.var 23) (.var 13))
private def ak005x354 : E := .add (.add (.mul (.var 21) ak005x309) (.mul (.var 22) ak005x341)) (.mul (.var 23) ak005x352)
private def ak005x356 : E := .add (.add (.mul (.var 21) ak005x311) (.mul (.var 22) ak005x343)) (.mul (.var 23) ak005x354)
private def ak005x366 : E := .mul (.num 2) (.var 14)
private def ak005x368 : E := .add (.add ak005x109 ak005x116) (.mul (.var 23) ak005x366)
private def ak005x370 : E := .add (.add (.mul (.var 21) ak005x321) (.mul (.var 22) ak005x352)) (.mul (.var 23) ak005x368)
private def ak005x372 : E := .add (.add (.mul (.var 21) ak005x323) (.mul (.var 22) ak005x354)) (.mul (.var 23) ak005x370)
private def ak005x375 : E := .mul (.var 30) (.add (.add (.mul ak005x325 (.var 24)) (.mul ak005x356 (.var 25))) (.mul ak005x372 (.var 26)))
private def ak005x386 : E := .mul (.var 30) (.add (.add (.mul ak005x325 (.var 27)) (.mul ak005x356 (.var 28))) (.mul ak005x372 (.var 29)))
private def ak005x395 : E := .add (.add (.mul (.var 24) ak005x295) (.mul (.var 25) ak005x311)) (.mul (.var 26) ak005x323)
private def ak005x401 : E := .add (.add (.mul (.var 24) ak005x311) (.mul (.var 25) ak005x343)) (.mul (.var 26) ak005x354)
private def ak005x408 : E := .add (.add (.mul (.var 24) ak005x323) (.mul (.var 25) ak005x354)) (.mul (.var 26) ak005x370)
private def ak005x411 : E := .mul (.var 30) (.add (.add (.mul ak005x395 (.var 24)) (.mul ak005x401 (.var 25))) (.mul ak005x408 (.var 26)))
private def ak005x419 : E := .mul (.var 30) (.add (.add (.mul ak005x395 (.var 27)) (.mul ak005x401 (.var 28))) (.mul ak005x408 (.var 29)))
private def ak005x421 : E := .add (.add (.mul (.var 15) ak005x375) (.mul (.var 16) ak005x411)) (.mul (.var 17) ak005x419)
private def ak005x423 : E := .add (.mul (.var 18) (.add (.add (.mul (.var 15) (.mul (.num 2) (.mul (.var 30) ak005x271))) (.mul (.var 16) ak005x375)) (.mul (.var 17) ak005x386))) (.mul (.var 19) ak005x421)
private def ak005x439 : E := .add (.mul (.add (.add (.mul (.var 27) ak005x295) (.mul (.var 28) ak005x311)) (.mul (.var 29) ak005x323)) (.var 27)) (.mul (.add (.add (.mul (.var 27) ak005x311) (.mul (.var 28) ak005x343)) (.mul (.var 29) ak005x354)) (.var 28))
private def ak005x447 : E := .mul (.var 30) (.add ak005x439 (.mul (.add (.add (.mul (.var 27) ak005x323) (.mul (.var 28) ak005x354)) (.mul (.var 29) ak005x370)) (.var 29)))
private def ak005x449 : E := .add (.add (.mul (.var 15) ak005x386) (.mul (.var 16) ak005x419)) (.mul (.var 17) ak005x447)
private def ak005x451 : E := .add ak005x423 (.mul (.var 20) ak005x449)
private def ak005x456 : E := .add (.add (.mul (.var 18) (.var 21)) (.mul (.var 19) (.var 24))) (.mul (.var 20) (.var 27))
private def ak005x461 : E := .add (.add (.mul (.var 15) (.var 21)) (.mul (.var 16) (.var 24))) (.mul (.var 17) (.var 27))
private def ak005x467 : E := .add (.add (.mul (.var 15) (.var 22)) (.mul (.var 16) (.var 25))) (.mul (.var 17) (.var 28))
private def ak005x474 : E := .add (.add (.mul (.var 15) (.var 23)) (.mul (.var 16) (.var 26))) (.mul (.var 17) (.var 29))
private def ak005x482 : E := .add (.add (.mul (.var 18) (.var 22)) (.mul (.var 19) (.var 25))) (.mul (.var 20) (.var 28))
private def ak005x487 : E := .add (.add (.mul ak005x461 (.var 1)) (.mul ak005x467 (.var 3))) (.mul ak005x474 (.var 4))
private def ak005x494 : E := .add (.add (.mul (.var 18) (.var 23)) (.mul (.var 19) (.var 26))) (.mul (.var 20) (.var 29))
private def ak005x499 : E := .add (.add (.mul ak005x461 (.var 2)) (.mul ak005x467 (.var 4))) (.mul ak005x474 (.var 5))
private def ak005x501 : E := .add (.add (.mul ak005x456 (.add (.add (.mul ak005x461 ak005x275) (.mul ak005x467 (.var 1))) (.mul ak005x474 (.var 2)))) (.mul ak005x482 ak005x487)) (.mul ak005x494 ak005x499)
private def ak005x508 : E := .add (.add (.mul ak005x461 (.var 3)) (.mul ak005x467 (.var 6))) (.mul ak005x474 (.var 7))
private def ak005x515 : E := .add (.add (.mul ak005x461 (.var 4)) (.mul ak005x467 (.var 7))) (.mul ak005x474 (.var 8))
private def ak005x517 : E := .add (.add (.mul ak005x456 ak005x487) (.mul ak005x482 ak005x508)) (.mul ak005x494 ak005x515)
private def ak005x527 : E := .add (.add (.mul ak005x461 (.var 5)) (.mul ak005x467 (.var 8))) (.mul ak005x474 (.var 9))
private def ak005x529 : E := .add (.add (.mul ak005x456 ak005x499) (.mul ak005x482 ak005x515)) (.mul ak005x494 ak005x527)
private def ak005x531 : E := .add (.add (.mul ak005x501 (.var 21)) (.mul ak005x517 (.var 22))) (.mul ak005x529 (.var 23))
private def ak005x546 : E := .add (.add (.mul ak005x461 (.var 7)) (.mul ak005x467 (.var 11))) (.mul ak005x474 (.var 12))
private def ak005x548 : E := .add (.add (.mul ak005x456 ak005x508) (.mul ak005x482 (.add (.add (.mul ak005x461 (.var 6)) (.mul ak005x467 ak005x330)) (.mul ak005x474 (.var 11))))) (.mul ak005x494 ak005x546)
private def ak005x558 : E := .add (.add (.mul ak005x461 (.var 8)) (.mul ak005x467 (.var 12))) (.mul ak005x474 (.var 13))
private def ak005x560 : E := .add (.add (.mul ak005x456 ak005x515) (.mul ak005x482 ak005x546)) (.mul ak005x494 ak005x558)
private def ak005x562 : E := .add (.add (.mul ak005x517 (.var 21)) (.mul ak005x548 (.var 22))) (.mul ak005x560 (.var 23))
private def ak005x577 : E := .add (.add (.mul ak005x456 ak005x527) (.mul ak005x482 ak005x558)) (.mul ak005x494 (.add (.add (.mul ak005x461 (.var 9)) (.mul ak005x467 (.var 13))) (.mul ak005x474 ak005x366)))
private def ak005x579 : E := .add (.add (.mul ak005x529 (.var 21)) (.mul ak005x560 (.var 22))) (.mul ak005x577 (.var 23))
private def ak005x582 : E := .mul (.var 30) (.add (.add (.mul (.var 21) ak005x531) (.mul (.var 22) ak005x562)) (.mul (.var 23) ak005x579))
private def ak005x589 : E := .add (.add (.mul (.var 24) ak005x280) (.mul (.var 25) ak005x286)) (.mul (.var 26) ak005x293)
private def ak005x595 : E := .add (.add (.mul (.var 24) ak005x286) (.mul (.var 25) ak005x302)) (.mul (.var 26) ak005x309)
private def ak005x602 : E := .add (.add (.mul (.var 24) ak005x293) (.mul (.var 25) ak005x309)) (.mul (.var 26) ak005x321)
private def ak005x604 : E := .add (.add (.mul (.var 24) ak005x589) (.mul (.var 25) ak005x595)) (.mul (.var 26) ak005x602)
private def ak005x611 : E := .add (.add (.mul (.var 24) ak005x302) (.mul (.var 25) ak005x334)) (.mul (.var 26) ak005x341)
private def ak005x618 : E := .add (.add (.mul (.var 24) ak005x309) (.mul (.var 25) ak005x341)) (.mul (.var 26) ak005x352)
private def ak005x620 : E := .add (.add (.mul (.var 24) ak005x595) (.mul (.var 25) ak005x611)) (.mul (.var 26) ak005x618)
private def ak005x630 : E := .add (.add (.mul (.var 24) ak005x321) (.mul (.var 25) ak005x352)) (.mul (.var 26) ak005x368)
private def ak005x632 : E := .add (.add (.mul (.var 24) ak005x602) (.mul (.var 25) ak005x618)) (.mul (.var 26) ak005x630)
private def ak005x635 : E := .mul (.var 30) (.add (.add (.mul ak005x604 (.var 24)) (.mul ak005x620 (.var 25))) (.mul ak005x632 (.var 26)))
private def ak005x643 : E := .mul (.var 30) (.add (.add (.mul ak005x604 (.var 27)) (.mul ak005x620 (.var 28))) (.mul ak005x632 (.var 29)))
private def ak005x645 : E := .add (.add (.mul (.var 15) ak005x411) (.mul (.var 16) ak005x635)) (.mul (.var 17) ak005x643)
private def ak005x663 : E := .add (.mul (.add (.add (.mul (.var 27) ak005x589) (.mul (.var 28) ak005x595)) (.mul (.var 29) ak005x602)) (.var 27)) (.mul (.add (.add (.mul (.var 27) ak005x595) (.mul (.var 28) ak005x611)) (.mul (.var 29) ak005x618)) (.var 28))
private def ak005x671 : E := .mul (.var 30) (.add ak005x663 (.mul (.add (.add (.mul (.var 27) ak005x602) (.mul (.var 28) ak005x618)) (.mul (.var 29) ak005x630)) (.var 29)))
private def ak005x673 : E := .add (.add (.mul (.var 15) ak005x419) (.mul (.var 16) ak005x643)) (.mul (.var 17) ak005x671)
private def ak005x675 : E := .add (.add (.mul (.var 18) ak005x421) (.mul (.var 19) ak005x645)) (.mul (.var 20) ak005x673)
private def ak005x680 : E := .add (.add (.mul ak005x501 (.var 24)) (.mul ak005x517 (.var 25))) (.mul ak005x529 (.var 26))
private def ak005x686 : E := .add (.add (.mul ak005x517 (.var 24)) (.mul ak005x548 (.var 25))) (.mul ak005x560 (.var 26))
private def ak005x693 : E := .add (.add (.mul ak005x529 (.var 24)) (.mul ak005x560 (.var 25))) (.mul ak005x577 (.var 26))
private def ak005x696 : E := .mul (.var 30) (.add (.add (.mul (.var 21) ak005x680) (.mul (.var 22) ak005x686)) (.mul (.var 23) ak005x693))
private def ak005x713 : E := .add (.add (.mul (.var 27) ak005x286) (.mul (.var 28) ak005x302)) (.mul (.var 29) ak005x309)
private def ak005x720 : E := .add (.add (.mul (.var 27) ak005x293) (.mul (.var 28) ak005x309)) (.mul (.var 29) ak005x321)
private def ak005x722 : E := .add (.add (.mul (.var 27) (.add (.add (.mul (.var 27) ak005x280) (.mul (.var 28) ak005x286)) (.mul (.var 29) ak005x293))) (.mul (.var 28) ak005x713)) (.mul (.var 29) ak005x720)
private def ak005x736 : E := .add (.add (.mul (.var 27) ak005x309) (.mul (.var 28) ak005x341)) (.mul (.var 29) ak005x352)
private def ak005x738 : E := .add (.add (.mul (.var 27) ak005x713) (.mul (.var 28) (.add (.add (.mul (.var 27) ak005x302) (.mul (.var 28) ak005x334)) (.mul (.var 29) ak005x341)))) (.mul (.var 29) ak005x736)
private def ak005x750 : E := .add (.add (.mul (.var 27) ak005x720) (.mul (.var 28) ak005x736)) (.mul (.var 29) (.add (.add (.mul (.var 27) ak005x321) (.mul (.var 28) ak005x352)) (.mul (.var 29) ak005x368)))
private def ak005x753 : E := .mul (.var 30) (.add (.add (.mul ak005x722 (.var 27)) (.mul ak005x738 (.var 28))) (.mul ak005x750 (.var 29)))
private def ak005x755 : E := .add (.add (.mul (.var 15) ak005x447) (.mul (.var 16) ak005x671)) (.mul (.var 17) ak005x753)
private def ak005x757 : E := .add (.add (.mul (.var 18) ak005x449) (.mul (.var 19) ak005x673)) (.mul (.var 20) ak005x755)
private def ak005x762 : E := .add (.add (.mul ak005x501 (.var 27)) (.mul ak005x517 (.var 28))) (.mul ak005x529 (.var 29))
private def ak005x768 : E := .add (.add (.mul ak005x517 (.var 27)) (.mul ak005x548 (.var 28))) (.mul ak005x560 (.var 29))
private def ak005x775 : E := .add (.add (.mul ak005x529 (.var 27)) (.mul ak005x560 (.var 28))) (.mul ak005x577 (.var 29))
private def ak005x778 : E := .mul (.var 30) (.add (.add (.mul (.var 21) ak005x762) (.mul (.var 22) ak005x768)) (.mul (.var 23) ak005x775))
private def ak005x784 : E := .mul (.var 30) (.add (.add (.mul (.var 24) ak005x531) (.mul (.var 25) ak005x562)) (.mul (.var 26) ak005x579))
private def ak005x800 : E := .add (.mul (.add (.mul (.var 0) (.var 24)) (.mul (.num 2) (.add (.mul (.var 1) (.var 25)) ak005x167))) (.var 24)) (.mul (.num 3) (.add (.mul (.add (.mul (.var 3) (.var 25)) (.mul ak005x223 (.var 26))) (.var 25)) (.mul ak005x187 (.var 26))))
private def ak005x813 : E := .add (.mul (.add (.mul (.add (.mul (.var 6) (.var 25)) (.mul ak005x234 (.var 26))) (.var 25)) (.mul (.mul ak005x238 (.var 26)) (.var 26))) (.var 25)) (.mul (.mul (.mul (.var 9) (.var 26)) (.var 26)) (.var 26))
private def ak005x828 : E := .add (.mul (.add (.mul (.add (.mul (.var 10) (.var 25)) (.mul ak005x251 (.var 26))) (.var 25)) (.mul (.mul ak005x255 (.var 26)) (.var 26))) (.var 25)) (.mul (.mul (.mul ak005x260 (.var 26)) (.var 26)) (.var 26))
private def ak005x835 : E := .add (.mul (.add (.mul ak005x800 (.var 24)) (.mul (.num 2) ak005x813)) (.var 24)) (.add (.mul ak005x828 (.var 25)) (.mul (.mul (.mul (.mul (.var 14) (.var 26)) (.var 26)) (.var 26)) (.var 26)))
private def ak005x844 : E := .add (.add (.mul (.var 24) ak005x275) (.mul (.var 25) (.var 1))) (.mul (.var 26) (.var 2))
private def ak005x850 : E := .add (.add (.mul (.var 24) (.var 1)) (.mul (.var 25) (.var 3))) (.mul (.var 26) (.var 4))
private def ak005x857 : E := .add (.add (.mul (.var 24) (.var 2)) (.mul (.var 25) (.var 4))) (.mul (.var 26) (.var 5))
private def ak005x859 : E := .add (.add (.mul (.var 24) ak005x844) (.mul (.var 25) ak005x850)) (.mul (.var 26) ak005x857)
private def ak005x866 : E := .add (.add (.mul (.var 24) (.var 3)) (.mul (.var 25) (.var 6))) (.mul (.var 26) (.var 7))
private def ak005x873 : E := .add (.add (.mul (.var 24) (.var 4)) (.mul (.var 25) (.var 7))) (.mul (.var 26) (.var 8))
private def ak005x875 : E := .add (.add (.mul (.var 24) ak005x850) (.mul (.var 25) ak005x866)) (.mul (.var 26) ak005x873)
private def ak005x885 : E := .add (.add (.mul (.var 24) (.var 5)) (.mul (.var 25) (.var 8))) (.mul (.var 26) (.var 9))
private def ak005x887 : E := .add (.add (.mul (.var 24) ak005x857) (.mul (.var 25) ak005x873)) (.mul (.var 26) ak005x885)
private def ak005x897 : E := .add (.add (.mul (.var 24) (.var 6)) (.mul (.var 25) ak005x330)) (.mul (.var 26) (.var 11))
private def ak005x904 : E := .add (.add (.mul (.var 24) (.var 7)) (.mul (.var 25) (.var 11))) (.mul (.var 26) (.var 12))
private def ak005x906 : E := .add (.add (.mul (.var 24) ak005x866) (.mul (.var 25) ak005x897)) (.mul (.var 26) ak005x904)
private def ak005x915 : E := .add (.add (.mul (.var 24) (.var 8)) ak005x131) (.mul (.var 26) (.var 13))
private def ak005x917 : E := .add (.add (.mul (.var 24) ak005x873) (.mul (.var 25) ak005x904)) (.mul (.var 26) ak005x915)
private def ak005x921 : E := .add (.mul (.add (.add (.mul (.var 24) ak005x859) (.mul (.var 25) ak005x875)) (.mul (.var 26) ak005x887)) (.var 27)) (.mul (.add (.add (.mul (.var 24) ak005x875) (.mul (.var 25) ak005x906)) (.mul (.var 26) ak005x917)) (.var 28))
private def ak005x930 : E := .add (.add ak005x130 ak005x137) (.mul (.var 26) ak005x366)
private def ak005x932 : E := .add (.add (.mul (.var 24) ak005x885) (.mul (.var 25) ak005x915)) (.mul (.var 26) ak005x930)
private def ak005x937 : E := .mul (.var 30) (.add ak005x921 (.mul (.add (.add (.mul (.var 24) ak005x887) (.mul (.var 25) ak005x917)) (.mul (.var 26) ak005x932)) (.var 29)))
private def ak005x941 : E := .add (.mul (.var 18) ak005x645) (.mul (.var 19) (.add (.add (.mul (.var 15) ak005x635) (.mul (.var 16) (.mul (.num 2) (.mul (.var 30) ak005x835)))) (.mul (.var 17) ak005x937)))
private def ak005x957 : E := .add (.mul (.add (.add (.mul (.var 27) ak005x859) (.mul (.var 28) ak005x875)) (.mul (.var 29) ak005x887)) (.var 27)) (.mul (.add (.add (.mul (.var 27) ak005x875) (.mul (.var 28) ak005x906)) (.mul (.var 29) ak005x917)) (.var 28))
private def ak005x965 : E := .mul (.var 30) (.add ak005x957 (.mul (.add (.add (.mul (.var 27) ak005x887) (.mul (.var 28) ak005x917)) (.mul (.var 29) ak005x932)) (.var 29)))
private def ak005x967 : E := .add (.add (.mul (.var 15) ak005x643) (.mul (.var 16) ak005x937)) (.mul (.var 17) ak005x965)
private def ak005x969 : E := .add ak005x941 (.mul (.var 20) ak005x967)
private def ak005x975 : E := .mul (.var 30) (.add (.add (.mul (.var 24) ak005x680) (.mul (.var 25) ak005x686)) (.mul (.var 26) ak005x693))
private def ak005x986 : E := .add (.add (.mul (.var 27) ak005x844) (.mul (.var 28) ak005x850)) (.mul (.var 29) ak005x857)
private def ak005x992 : E := .add (.add (.mul (.var 27) ak005x850) (.mul (.var 28) ak005x866)) (.mul (.var 29) ak005x873)
private def ak005x999 : E := .add (.add (.mul (.var 27) ak005x857) (.mul (.var 28) ak005x873)) (.mul (.var 29) ak005x885)
private def ak005x1008 : E := .add (.add (.mul (.var 27) ak005x866) (.mul (.var 28) ak005x897)) (.mul (.var 29) ak005x904)
private def ak005x1015 : E := .add (.add (.mul (.var 27) ak005x873) (.mul (.var 28) ak005x904)) (.mul (.var 29) ak005x915)
private def ak005x1019 : E := .add (.mul (.add (.add (.mul (.var 27) ak005x986) (.mul (.var 28) ak005x992)) (.mul (.var 29) ak005x999)) (.var 27)) (.mul (.add (.add (.mul (.var 27) ak005x992) (.mul (.var 28) ak005x1008)) (.mul (.var 29) ak005x1015)) (.var 28))
private def ak005x1027 : E := .add (.add (.mul (.var 27) ak005x885) (.mul (.var 28) ak005x915)) (.mul (.var 29) ak005x930)
private def ak005x1032 : E := .mul (.var 30) (.add ak005x1019 (.mul (.add (.add (.mul (.var 27) ak005x999) (.mul (.var 28) ak005x1015)) (.mul (.var 29) ak005x1027)) (.var 29)))
private def ak005x1034 : E := .add (.add (.mul (.var 15) ak005x671) (.mul (.var 16) ak005x965)) (.mul (.var 17) ak005x1032)
private def ak005x1036 : E := .add (.add (.mul (.var 18) ak005x673) (.mul (.var 19) ak005x967)) (.mul (.var 20) ak005x1034)
private def ak005x1042 : E := .mul (.var 30) (.add (.add (.mul (.var 24) ak005x762) (.mul (.var 25) ak005x768)) (.mul (.var 26) ak005x775))
private def ak005x1048 : E := .mul (.var 30) (.add (.add (.mul (.var 27) ak005x531) (.mul (.var 28) ak005x562)) (.mul (.var 29) ak005x579))
private def ak005x1054 : E := .mul (.var 30) (.add (.add (.mul (.var 27) ak005x680) (.mul (.var 28) ak005x686)) (.mul (.var 29) ak005x693))
private def ak005x1076 : E := .add (.mul (.add (.mul (.var 0) (.var 27)) (.mul (.num 2) (.add (.mul (.var 1) (.var 28)) (.mul (.var 2) (.var 29))))) (.var 27)) (.mul (.num 3) (.add (.mul (.add (.mul (.var 3) (.var 28)) (.mul ak005x223 (.var 29))) (.var 28)) (.mul (.mul (.var 5) (.var 29)) (.var 29))))
private def ak005x1089 : E := .add (.mul (.add (.mul (.add (.mul (.var 6) (.var 28)) (.mul ak005x234 (.var 29))) (.var 28)) (.mul (.mul ak005x238 (.var 29)) (.var 29))) (.var 28)) (.mul (.mul (.mul (.var 9) (.var 29)) (.var 29)) (.var 29))
private def ak005x1104 : E := .add (.mul (.add (.mul (.add (.mul (.var 10) (.var 28)) (.mul ak005x251 (.var 29))) (.var 28)) (.mul (.mul ak005x255 (.var 29)) (.var 29))) (.var 28)) (.mul (.mul (.mul ak005x260 (.var 29)) (.var 29)) (.var 29))
private def ak005x1111 : E := .add (.mul (.add (.mul ak005x1076 (.var 27)) (.mul (.num 2) ak005x1089)) (.var 27)) (.add (.mul ak005x1104 (.var 28)) (.mul (.mul (.mul (.mul (.var 14) (.var 29)) (.var 29)) (.var 29)) (.var 29)))
private def ak005x1117 : E := .add (.add (.mul (.var 18) ak005x755) (.mul (.var 19) ak005x1034)) (.mul (.var 20) (.add (.add (.mul (.var 15) ak005x753) (.mul (.var 16) ak005x1032)) (.mul (.var 17) (.mul (.num 2) (.mul (.var 30) ak005x1111)))))
private def ak005x1123 : E := .mul (.var 30) (.add (.add (.mul (.var 27) ak005x762) (.mul (.var 28) ak005x768)) (.mul (.var 29) ak005x775))
private def ak005x1140 : E := .add (.mul (.add (.mul (.var 3) (.var 0)) (.mul (.num 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 2))))) (.var 0)) (.mul (.num 3) (.add (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.mul (.num 2) (.var 7)) (.var 2))) (.var 1)) (.mul (.mul (.var 8) (.var 2)) (.var 2))))
private def ak005x1153 : E := .add (.mul (.add (.mul (.add ak005x36 (.mul (.mul (.num 3) (.var 10)) (.var 2))) (.var 1)) (.mul (.mul (.mul (.num 3) (.var 11)) (.var 2)) (.var 2))) (.var 1)) (.mul (.mul ak005x72 (.var 2)) (.var 2))
private def ak005x1170 : E := .add (.mul (.add (.mul (.add (.mul (.var 13) (.var 1)) (.mul ak005x366 (.var 2))) (.var 1)) (.mul (.mul (.mul (.num 3) (.var 15)) (.var 2)) (.var 2))) (.var 1)) (.mul (.mul (.mul (.mul (.num 2) (.var 16)) (.var 2)) (.var 2)) (.var 2))
private def ak005x1177 : E := .add (.mul (.add (.mul ak005x1140 (.var 0)) (.mul (.num 2) ak005x1153)) (.var 0)) (.add (.mul ak005x1170 (.var 1)) (.mul (.mul (.mul (.mul (.var 17) (.var 2)) (.var 2)) (.var 2)) (.var 2)))
private def ak005x1189 : E := .add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7))
private def ak005x1196 : E := .add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8))
private def ak005x1198 : E := .add (.add (.mul (.var 0) (.add (.add (.mul (.var 0) (.mul (.num 2) (.var 3))) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))) (.mul (.var 1) ak005x1189)) (.mul (.var 2) ak005x1196)
private def ak005x1205 : E := .add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 9))) (.mul (.var 2) (.var 10))
private def ak005x1212 : E := .add (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 10))) (.mul (.var 2) (.var 11))
private def ak005x1214 : E := .add (.add (.mul (.var 0) ak005x1189) (.mul (.var 1) ak005x1205)) (.mul (.var 2) ak005x1212)
private def ak005x1224 : E := .add (.add (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 11))) (.mul (.var 2) (.var 12))
private def ak005x1226 : E := .add (.add (.mul (.var 0) ak005x1196) (.mul (.var 1) ak005x1212)) (.mul (.var 2) ak005x1224)
private def ak005x1243 : E := .add (.add (.mul (.var 0) (.var 10)) (.mul (.var 1) (.var 14))) (.mul (.var 2) (.var 15))
private def ak005x1246 : E := .mul (.var 1) (.add (.add (.mul (.var 0) ak005x1205) (.mul (.var 1) (.add (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) ak005x260)) (.mul (.var 2) (.var 14))))) (.mul (.var 2) ak005x1243))
private def ak005x1255 : E := .add (.add (.mul (.var 0) (.var 11)) (.mul (.var 1) (.var 15))) (.mul (.var 2) (.var 16))
private def ak005x1257 : E := .add (.add (.mul (.var 0) ak005x1212) (.mul (.var 1) ak005x1243)) (.mul (.var 2) ak005x1255)
private def ak005x1261 : E := .add (.mul (.add (.add (.mul (.var 0) ak005x1198) (.mul (.var 1) ak005x1214)) (.mul (.var 2) ak005x1226)) (.var 0)) (.mul (.add (.add (.mul (.var 0) ak005x1214) ak005x1246) (.mul (.var 2) ak005x1257)) (.var 1))
private def ak005x1275 : E := .add (.add (.mul (.var 0) ak005x1224) (.mul (.var 1) ak005x1255)) (.mul (.var 2) (.add (.add (.mul (.var 0) (.var 12)) (.mul (.var 1) (.var 16))) (.mul (.var 2) (.mul (.num 2) (.var 17)))))
private def ak005x1280 : E := .divN (.add ak005x1261 (.mul (.add (.add (.mul (.var 0) ak005x1226) (.mul (.var 1) ak005x1257)) (.mul (.var 2) ak005x1275)) (.var 2))) 1
private def ak005x1282 : E := .mul (.var 15) (.num 1)
private def ak005x1285 : E := .mul (.var 15) (.num 0)
private def ak005x1286 : E := .mul (.var 1) ak005x1285
private def ak005x1287 : E := .mul (.var 2) ak005x1285
private def ak005x1292 : E := .mul (.var 3) ak005x1285
private def ak005x1293 : E := .mul ak005x223 ak005x1285
private def ak005x1297 : E := .mul (.mul (.var 5) ak005x1285) ak005x1285
private def ak005x1300 : E := .add (.mul (.add (.mul (.var 0) ak005x1282) (.mul (.num 2) (.add ak005x1286 ak005x1287))) ak005x1282) (.mul (.num 3) (.add (.mul (.add ak005x1292 ak005x1293) ak005x1285) ak005x1297))
private def ak005x1302 : E := .mul (.var 6) ak005x1285
private def ak005x1303 : E := .mul ak005x234 ak005x1285
private def ak005x1307 : E := .mul (.mul ak005x238 ak005x1285) ak005x1285
private def ak005x1312 : E := .mul (.mul (.mul (.var 9) ak005x1285) ak005x1285) ak005x1285
private def ak005x1317 : E := .mul (.var 10) ak005x1285
private def ak005x1318 : E := .mul ak005x251 ak005x1285
private def ak005x1322 : E := .mul (.mul ak005x255 ak005x1285) ak005x1285
private def ak005x1327 : E := .mul (.mul (.mul ak005x260 ak005x1285) ak005x1285) ak005x1285
private def ak005x1333 : E := .mul (.mul (.mul (.mul (.var 14) ak005x1285) ak005x1285) ak005x1285) ak005x1285
private def ak005x1335 : E := .add (.mul (.add (.mul ak005x1300 ak005x1282) (.mul (.num 2) (.add (.mul (.add (.mul (.add ak005x1302 ak005x1303) ak005x1285) ak005x1307) ak005x1285) ak005x1312))) ak005x1282) (.add (.mul (.add (.mul (.add (.mul (.add ak005x1317 ak005x1318) ak005x1285) ak005x1322) ak005x1285) ak005x1327) ak005x1285) ak005x1333)
private def ak005x1337 : E := .mul (.pow (.var 15) 4) (.var 0)
private def ak005x1339 : E := .mul ak005x1285 (.var 1)
private def ak005x1341 : E := .mul ak005x1285 (.var 2)
private def ak005x1342 : E := .add (.add (.mul ak005x1282 ak005x275) ak005x1339) ak005x1341
private def ak005x1344 : E := .mul ak005x1282 (.var 1)
private def ak005x1345 : E := .mul ak005x1285 (.var 3)
private def ak005x1347 : E := .mul ak005x1285 (.var 4)
private def ak005x1348 : E := .add (.add ak005x1344 ak005x1345) ak005x1347
private def ak005x1349 : E := .mul ak005x1285 ak005x1348
private def ak005x1353 : E := .mul ak005x1285 (.var 5)
private def ak005x1354 : E := .add (.add (.mul ak005x1282 (.var 2)) ak005x1347) ak005x1353
private def ak005x1355 : E := .mul ak005x1285 ak005x1354
private def ak005x1356 : E := .add (.add (.mul ak005x1282 ak005x1342) ak005x1349) ak005x1355
private def ak005x1358 : E := .mul ak005x1282 ak005x1348
private def ak005x1359 : E := .mul ak005x1282 (.var 3)
private def ak005x1360 : E := .mul ak005x1285 (.var 6)
private def ak005x1362 : E := .mul ak005x1285 (.var 7)
private def ak005x1363 : E := .add (.add ak005x1359 ak005x1360) ak005x1362
private def ak005x1364 : E := .mul ak005x1285 ak005x1363
private def ak005x1366 : E := .mul ak005x1282 (.var 4)
private def ak005x1368 : E := .mul ak005x1285 (.var 8)
private def ak005x1369 : E := .add (.add ak005x1366 ak005x1362) ak005x1368
private def ak005x1370 : E := .mul ak005x1285 ak005x1369
private def ak005x1371 : E := .add (.add ak005x1358 ak005x1364) ak005x1370
private def ak005x1372 : E := .mul ak005x1285 ak005x1371
private def ak005x1374 : E := .mul ak005x1282 ak005x1354
private def ak005x1378 : E := .mul ak005x1285 (.var 9)
private def ak005x1379 : E := .add (.add (.mul ak005x1282 (.var 5)) ak005x1368) ak005x1378
private def ak005x1380 : E := .mul ak005x1285 ak005x1379
private def ak005x1381 : E := .add (.add ak005x1374 ak005x1370) ak005x1380
private def ak005x1382 : E := .mul ak005x1285 ak005x1381
private def ak005x1384 : E := .mul (.add (.add (.mul ak005x1282 ak005x1356) ak005x1372) ak005x1382) ak005x1285
private def ak005x1385 : E := .mul ak005x1282 ak005x1371
private def ak005x1386 : E := .mul ak005x1282 ak005x1363
private def ak005x1387 : E := .mul ak005x1282 (.var 6)
private def ak005x1390 : E := .mul ak005x1285 (.var 11)
private def ak005x1391 : E := .add (.add ak005x1387 (.mul ak005x1285 ak005x330)) ak005x1390
private def ak005x1392 : E := .mul ak005x1285 ak005x1391
private def ak005x1394 : E := .mul ak005x1282 (.var 7)
private def ak005x1396 : E := .mul ak005x1285 (.var 12)
private def ak005x1397 : E := .add (.add ak005x1394 ak005x1390) ak005x1396
private def ak005x1398 : E := .mul ak005x1285 ak005x1397
private def ak005x1399 : E := .add (.add ak005x1386 ak005x1392) ak005x1398
private def ak005x1400 : E := .mul ak005x1285 ak005x1399
private def ak005x1402 : E := .mul ak005x1282 ak005x1369
private def ak005x1404 : E := .mul ak005x1282 (.var 8)
private def ak005x1406 : E := .mul ak005x1285 (.var 13)
private def ak005x1407 : E := .add (.add ak005x1404 ak005x1396) ak005x1406
private def ak005x1408 : E := .mul ak005x1285 ak005x1407
private def ak005x1409 : E := .add (.add ak005x1402 ak005x1398) ak005x1408
private def ak005x1410 : E := .mul ak005x1285 ak005x1409
private def ak005x1411 : E := .add (.add ak005x1385 ak005x1400) ak005x1410
private def ak005x1414 : E := .mul ak005x1282 ak005x1381
private def ak005x1416 : E := .mul ak005x1282 ak005x1379
private def ak005x1420 : E := .mul ak005x1285 ak005x366
private def ak005x1421 : E := .add (.add (.mul ak005x1282 (.var 9)) ak005x1406) ak005x1420
private def ak005x1422 : E := .mul ak005x1285 ak005x1421
private def ak005x1423 : E := .add (.add ak005x1416 ak005x1408) ak005x1422
private def ak005x1424 : E := .mul ak005x1285 ak005x1423
private def ak005x1425 : E := .add (.add ak005x1414 ak005x1410) ak005x1424
private def ak005x1427 : E := .add (.add ak005x1384 (.mul ak005x1411 ak005x1282)) (.mul ak005x1425 ak005x1285)
private def ak005x1428 : E := .mul (.pow (.var 15) 4) (.var 1)
private def ak005x1432 : E := .add (.add ak005x1384 (.mul ak005x1411 ak005x1285)) (.mul ak005x1425 ak005x1282)
private def ak005x1433 : E := .mul (.pow (.var 15) 4) (.var 2)
private def ak005x1434 : E := .mul ak005x1285 ak005x1356
private def ak005x1437 : E := .mul (.add (.add ak005x1434 ak005x1385) ak005x1382) ak005x1285
private def ak005x1440 : E := .add (.add ak005x1372 (.mul ak005x1282 ak005x1399)) ak005x1410
private def ak005x1443 : E := .mul ak005x1282 ak005x1409
private def ak005x1445 : E := .add (.add ak005x1382 ak005x1443) ak005x1424
private def ak005x1447 : E := .add (.add ak005x1437 (.mul ak005x1440 ak005x1282)) (.mul ak005x1445 ak005x1285)
private def ak005x1448 : E := .mul (.pow (.var 15) 4) (.var 3)
private def ak005x1452 : E := .add (.add ak005x1437 (.mul ak005x1440 ak005x1285)) (.mul ak005x1445 ak005x1282)
private def ak005x1453 : E := .mul (.pow (.var 15) 4) (.var 4)
private def ak005x1465 : E := .add (.add (.mul (.add (.add ak005x1434 ak005x1372) ak005x1414) ak005x1285) (.mul (.add (.add ak005x1372 ak005x1400) ak005x1443) ak005x1285)) (.mul (.add (.add ak005x1382 ak005x1410) (.mul ak005x1282 ak005x1423)) ak005x1282)
private def ak005x1466 : E := .mul (.pow (.var 15) 4) (.var 5)
private def ak005x1467 : E := .mul ak005x1285 ak005x1342
private def ak005x1470 : E := .mul ak005x1285 (.add (.add ak005x1467 ak005x1358) ak005x1355)
private def ak005x1472 : E := .add (.add ak005x1349 ak005x1386) ak005x1370
private def ak005x1476 : E := .add (.add ak005x1355 ak005x1402) ak005x1380
private def ak005x1477 : E := .mul ak005x1285 ak005x1476
private def ak005x1479 : E := .mul (.add (.add ak005x1470 (.mul ak005x1282 ak005x1472)) ak005x1477) ak005x1285
private def ak005x1480 : E := .mul ak005x1285 ak005x1472
private def ak005x1483 : E := .add (.add ak005x1364 (.mul ak005x1282 ak005x1391)) ak005x1398
private def ak005x1486 : E := .mul ak005x1282 ak005x1397
private def ak005x1488 : E := .add (.add ak005x1370 ak005x1486) ak005x1408
private def ak005x1489 : E := .mul ak005x1285 ak005x1488
private def ak005x1490 : E := .add (.add ak005x1480 (.mul ak005x1282 ak005x1483)) ak005x1489
private def ak005x1493 : E := .mul ak005x1282 ak005x1488
private def ak005x1495 : E := .mul ak005x1282 ak005x1407
private def ak005x1497 : E := .add (.add ak005x1380 ak005x1495) ak005x1422
private def ak005x1499 : E := .add (.add ak005x1477 ak005x1493) (.mul ak005x1285 ak005x1497)
private def ak005x1501 : E := .add (.add ak005x1479 (.mul ak005x1490 ak005x1282)) (.mul ak005x1499 ak005x1285)
private def ak005x1502 : E := .mul (.pow (.var 15) 4) (.var 6)
private def ak005x1506 : E := .add (.add ak005x1479 (.mul ak005x1490 ak005x1285)) (.mul ak005x1499 ak005x1282)
private def ak005x1507 : E := .mul (.pow (.var 15) 4) (.var 7)
private def ak005x1521 : E := .add (.add (.mul (.add (.add ak005x1470 ak005x1480) (.mul ak005x1282 ak005x1476)) ak005x1285) (.mul (.add (.add ak005x1480 (.mul ak005x1285 ak005x1483)) ak005x1493) ak005x1285)) (.mul (.add (.add ak005x1477 ak005x1489) (.mul ak005x1282 ak005x1497)) ak005x1282)
private def ak005x1522 : E := .mul (.pow (.var 15) 4) (.var 8)
private def ak005x1528 : E := .mul ak005x1285 (.add (.add ak005x1349 ak005x1364) ak005x1402)
private def ak005x1531 : E := .add (.add ak005x1355 ak005x1370) ak005x1416
private def ak005x1540 : E := .add (.add ak005x1370 ak005x1398) ak005x1495
private def ak005x1544 : E := .add (.mul (.add (.add (.mul ak005x1285 (.add (.add ak005x1467 ak005x1349) ak005x1374)) ak005x1528) (.mul ak005x1282 ak005x1531)) ak005x1285) (.mul (.add (.add ak005x1528 (.mul ak005x1285 (.add (.add ak005x1364 ak005x1392) ak005x1486))) (.mul ak005x1282 ak005x1540)) ak005x1285)
private def ak005x1554 : E := .add ak005x1544 (.mul (.add (.add (.mul ak005x1285 ak005x1531) (.mul ak005x1285 ak005x1540)) (.mul ak005x1282 (.add (.add ak005x1380 ak005x1408) (.mul ak005x1282 ak005x1421)))) ak005x1282)
private def ak005x1555 : E := .mul (.pow (.var 15) 4) (.var 9)
private def ak005x1556 : E := .mul (.var 0) ak005x1285
private def ak005x1567 : E := .add (.mul (.add ak005x1556 (.mul (.num 2) (.add (.mul (.var 1) ak005x1282) ak005x1287))) ak005x1285) (.mul (.num 3) (.add (.mul (.add (.mul (.var 3) ak005x1282) ak005x1293) ak005x1282) ak005x1297))
private def ak005x1577 : E := .mul (.add (.mul ak005x1567 ak005x1285) (.mul (.num 2) (.add (.mul (.add (.mul (.add (.mul (.var 6) ak005x1282) ak005x1303) ak005x1282) ak005x1307) ak005x1282) ak005x1312))) ak005x1285
private def ak005x1586 : E := .add ak005x1577 (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 10) ak005x1282) ak005x1318) ak005x1282) ak005x1322) ak005x1282) ak005x1327) ak005x1282) ak005x1333)
private def ak005x1587 : E := .mul (.pow (.var 15) 4) (.var 10)
private def ak005x1591 : E := .mul ak005x1285 (.add (.add (.mul ak005x1285 ak005x275) ak005x1344) ak005x1341)
private def ak005x1593 : E := .add (.add ak005x1339 ak005x1359) ak005x1347
private def ak005x1597 : E := .add (.add ak005x1341 ak005x1366) ak005x1353
private def ak005x1598 : E := .mul ak005x1285 ak005x1597
private def ak005x1600 : E := .mul ak005x1285 (.add (.add ak005x1591 (.mul ak005x1282 ak005x1593)) ak005x1598)
private def ak005x1601 : E := .mul ak005x1285 ak005x1593
private def ak005x1603 : E := .add (.add ak005x1345 ak005x1387) ak005x1362
private def ak005x1607 : E := .add (.add ak005x1347 ak005x1394) ak005x1368
private def ak005x1608 : E := .mul ak005x1285 ak005x1607
private def ak005x1609 : E := .add (.add ak005x1601 (.mul ak005x1282 ak005x1603)) ak005x1608
private def ak005x1612 : E := .mul ak005x1282 ak005x1607
private def ak005x1615 : E := .add (.add ak005x1353 ak005x1404) ak005x1378
private def ak005x1616 : E := .mul ak005x1285 ak005x1615
private def ak005x1617 : E := .add (.add ak005x1598 ak005x1612) ak005x1616
private def ak005x1618 : E := .mul ak005x1285 ak005x1617
private def ak005x1621 : E := .mul ak005x1285 ak005x1609
private def ak005x1622 : E := .mul ak005x1285 ak005x1603
private def ak005x1625 : E := .add (.add ak005x1360 (.mul ak005x1282 ak005x330)) ak005x1390
private def ak005x1630 : E := .add (.add ak005x1362 (.mul ak005x1282 (.var 11))) ak005x1396
private def ak005x1631 : E := .mul ak005x1285 ak005x1630
private def ak005x1632 : E := .add (.add ak005x1622 (.mul ak005x1282 ak005x1625)) ak005x1631
private def ak005x1635 : E := .mul ak005x1282 ak005x1630
private def ak005x1639 : E := .add (.add ak005x1368 (.mul ak005x1282 (.var 12))) ak005x1406
private def ak005x1640 : E := .mul ak005x1285 ak005x1639
private def ak005x1641 : E := .add (.add ak005x1608 ak005x1635) ak005x1640
private def ak005x1642 : E := .mul ak005x1285 ak005x1641
private def ak005x1646 : E := .mul ak005x1282 ak005x1641
private def ak005x1648 : E := .mul ak005x1282 ak005x1639
private def ak005x1652 : E := .add (.add ak005x1378 (.mul ak005x1282 (.var 13))) ak005x1420
private def ak005x1654 : E := .add (.add ak005x1616 ak005x1648) (.mul ak005x1285 ak005x1652)
private def ak005x1658 : E := .add (.add (.mul (.add (.add ak005x1600 (.mul ak005x1282 ak005x1609)) ak005x1618) ak005x1285) (.mul (.add (.add ak005x1621 (.mul ak005x1282 ak005x1632)) ak005x1642) ak005x1285)) (.mul (.add (.add ak005x1618 ak005x1646) (.mul ak005x1285 ak005x1654)) ak005x1282)
private def ak005x1659 : E := .mul (.pow (.var 15) 4) (.var 11)
private def ak005x1673 : E := .add (.add (.mul (.add (.add ak005x1600 ak005x1621) (.mul ak005x1282 ak005x1617)) ak005x1285) (.mul (.add (.add ak005x1621 (.mul ak005x1285 ak005x1632)) ak005x1646) ak005x1285)) (.mul (.add (.add ak005x1618 ak005x1642) (.mul ak005x1282 ak005x1654)) ak005x1282)
private def ak005x1674 : E := .mul (.pow (.var 15) 4) (.var 12)
private def ak005x1681 : E := .mul ak005x1285 (.add (.add ak005x1601 ak005x1622) ak005x1612)
private def ak005x1685 : E := .add (.add ak005x1598 ak005x1608) (.mul ak005x1282 ak005x1615)
private def ak005x1695 : E := .add (.add ak005x1608 ak005x1631) ak005x1648
private def ak005x1699 : E := .add (.mul (.add (.add (.mul ak005x1285 (.add (.add ak005x1591 ak005x1601) (.mul ak005x1282 ak005x1597))) ak005x1681) (.mul ak005x1282 ak005x1685)) ak005x1285) (.mul (.add (.add ak005x1681 (.mul ak005x1285 (.add (.add ak005x1622 (.mul ak005x1285 ak005x1625)) ak005x1635))) (.mul ak005x1282 ak005x1695)) ak005x1285)
private def ak005x1709 : E := .add ak005x1699 (.mul (.add (.add (.mul ak005x1285 ak005x1685) (.mul ak005x1285 ak005x1695)) (.mul ak005x1282 (.add (.add ak005x1616 ak005x1640) (.mul ak005x1282 ak005x1652)))) ak005x1282)
private def ak005x1710 : E := .mul (.pow (.var 15) 4) (.var 13)
private def ak005x1723 : E := .add (.mul (.add ak005x1556 (.mul (.num 2) (.add ak005x1286 (.mul (.var 2) ak005x1282)))) ak005x1285) (.mul (.num 3) (.add (.mul (.add ak005x1292 (.mul ak005x223 ak005x1282)) ak005x1285) (.mul (.mul (.var 5) ak005x1282) ak005x1282)))
private def ak005x1735 : E := .add (.mul (.add (.mul (.add ak005x1302 (.mul ak005x234 ak005x1282)) ak005x1285) (.mul (.mul ak005x238 ak005x1282) ak005x1282)) ak005x1285) (.mul (.mul (.mul (.var 9) ak005x1282) ak005x1282) ak005x1282)
private def ak005x1749 : E := .add (.mul (.add (.mul (.add ak005x1317 (.mul ak005x251 ak005x1282)) ak005x1285) (.mul (.mul ak005x255 ak005x1282) ak005x1282)) ak005x1285) (.mul (.mul (.mul ak005x260 ak005x1282) ak005x1282) ak005x1282)
private def ak005x1756 : E := .add (.mul (.add (.mul ak005x1723 ak005x1285) (.mul (.num 2) ak005x1735)) ak005x1285) (.add (.mul ak005x1749 ak005x1285) (.mul (.mul (.mul (.mul (.var 14) ak005x1282) ak005x1282) ak005x1282) ak005x1282))
private def ak005x1757 : E := .mul (.pow (.var 15) 4) (.var 14)
private def ak005x1759 : E := .mul (.num 0) (.var 1)
private def ak005x1761 : E := .mul (.num 0) (.var 2)
private def ak005x1764 : E := .mul (.num 1) (.var 1)
private def ak005x1765 : E := .mul (.num 0) (.var 3)
private def ak005x1767 : E := .mul (.num 0) (.var 4)
private def ak005x1768 : E := .add (.add ak005x1764 ak005x1765) ak005x1767
private def ak005x1771 : E := .mul (.num 1) (.var 2)
private def ak005x1773 : E := .mul (.num 0) (.var 5)
private def ak005x1774 : E := .add (.add ak005x1771 ak005x1767) ak005x1773
private def ak005x1778 : E := .mul (.num 1) (.var 3)
private def ak005x1779 : E := .mul (.num 0) (.var 6)
private def ak005x1781 : E := .mul (.num 0) (.var 7)
private def ak005x1782 : E := .add (.add ak005x1778 ak005x1779) ak005x1781
private def ak005x1785 : E := .mul (.num 1) (.var 4)
private def ak005x1787 : E := .mul (.num 0) (.var 8)
private def ak005x1788 : E := .add (.add ak005x1785 ak005x1781) ak005x1787
private def ak005x1791 : E := .add (.add (.add (.mul (.var 15) (.add (.add (.mul (.num 1) ak005x275) ak005x1759) ak005x1761)) (.mul (.var 16) ak005x1768)) (.mul (.var 17) ak005x1774)) (.add (.add (.mul (.var 18) ak005x1768) (.mul (.var 19) ak005x1782)) (.mul (.var 20) ak005x1788))
private def ak005x1795 : E := .mul (.num 1) (.var 5)
private def ak005x1797 : E := .mul (.num 0) (.var 9)
private def ak005x1798 : E := .add (.add ak005x1795 ak005x1787) ak005x1797
private def ak005x1804 : E := .mul (.num 0) ak005x275
private def ak005x1809 : E := .add (.add ak005x1759 ak005x1778) ak005x1767
private def ak005x1813 : E := .add (.add ak005x1761 ak005x1785) ak005x1773
private def ak005x1817 : E := .mul (.num 1) (.var 6)
private def ak005x1819 : E := .add (.add ak005x1765 ak005x1817) ak005x1781
private def ak005x1822 : E := .mul (.num 1) (.var 7)
private def ak005x1824 : E := .add (.add ak005x1767 ak005x1822) ak005x1787
private def ak005x1827 : E := .add (.add (.add (.mul (.var 15) (.add (.add ak005x1804 ak005x1764) ak005x1761)) (.mul (.var 16) ak005x1809)) (.mul (.var 17) ak005x1813)) (.add (.add (.mul (.var 18) ak005x1809) (.mul (.var 19) ak005x1819)) (.mul (.var 20) ak005x1824))
private def ak005x1831 : E := .mul (.num 1) (.var 8)
private def ak005x1833 : E := .add (.add ak005x1773 ak005x1831) ak005x1797
private def ak005x1839 : E := .add (.mul (.var 24) (.neg (.add ak005x1791 (.add (.add (.mul (.var 21) ak005x1774) (.mul (.var 22) ak005x1788)) (.mul (.var 23) ak005x1798))))) (.mul (.var 25) (.neg (.add ak005x1827 (.add (.add (.mul (.var 21) ak005x1813) (.mul (.var 22) ak005x1824)) (.mul (.var 23) ak005x1833)))))
private def ak005x1844 : E := .add (.add ak005x1759 ak005x1765) ak005x1785
private def ak005x1848 : E := .add (.add ak005x1761 ak005x1767) ak005x1795
private def ak005x1853 : E := .add (.add ak005x1765 ak005x1779) ak005x1822
private def ak005x1857 : E := .add (.add ak005x1767 ak005x1781) ak005x1831
private def ak005x1860 : E := .add (.add (.add (.mul (.var 15) (.add (.add ak005x1804 ak005x1759) ak005x1771)) (.mul (.var 16) ak005x1844)) (.mul (.var 17) ak005x1848)) (.add (.add (.mul (.var 18) ak005x1844) (.mul (.var 19) ak005x1853)) (.mul (.var 20) ak005x1857))
private def ak005x1865 : E := .mul (.num 1) (.var 9)
private def ak005x1866 : E := .add (.add ak005x1773 ak005x1787) ak005x1865
private def ak005x1872 : E := .add ak005x1839 (.mul (.var 26) (.neg (.add ak005x1860 (.add (.add (.mul (.var 21) ak005x1848) (.mul (.var 22) ak005x1857)) (.mul (.var 23) ak005x1866)))))
private def ak005x1883 : E := .add (.add (.add (.mul (.var 15) ak005x844) (.mul (.var 16) ak005x850)) (.mul (.var 17) ak005x857)) (.add (.add (.mul (.var 18) ak005x850) (.mul (.var 19) ak005x866)) (.mul (.var 20) ak005x873))
private def ak005x1890 : E := .neg (.add ak005x1883 (.add (.add (.mul (.var 21) ak005x857) (.mul (.var 22) ak005x873)) (.mul (.var 23) ak005x885)))
private def ak005x1897 : E := .mul (.num 0) ak005x330
private def ak005x1899 : E := .mul (.num 0) (.var 11)
private def ak005x1904 : E := .mul (.num 0) (.var 12)
private def ak005x1905 : E := .add (.add ak005x1822 ak005x1899) ak005x1904
private def ak005x1908 : E := .add (.add (.add (.mul (.var 15) ak005x1768) (.mul (.var 16) ak005x1782)) (.mul (.var 17) ak005x1788)) (.add (.add (.mul (.var 18) ak005x1782) (.mul (.var 19) (.add (.add ak005x1817 ak005x1897) ak005x1899))) (.mul (.var 20) ak005x1905))
private def ak005x1913 : E := .mul (.num 0) (.var 13)
private def ak005x1914 : E := .add (.add ak005x1831 ak005x1904) ak005x1913
private def ak005x1931 : E := .mul (.num 1) (.var 11)
private def ak005x1933 : E := .add (.add ak005x1781 ak005x1931) ak005x1904
private def ak005x1936 : E := .add (.add (.add (.mul (.var 15) ak005x1809) (.mul (.var 16) ak005x1819)) (.mul (.var 17) ak005x1824)) (.add (.add (.mul (.var 18) ak005x1819) (.mul (.var 19) (.add (.add ak005x1779 (.mul (.num 1) ak005x330)) ak005x1899))) (.mul (.var 20) ak005x1933))
private def ak005x1940 : E := .mul (.num 1) (.var 12)
private def ak005x1942 : E := .add (.add ak005x1787 ak005x1940) ak005x1913
private def ak005x1948 : E := .add (.mul (.var 24) (.neg (.add ak005x1908 (.add (.add (.mul (.var 21) ak005x1788) (.mul (.var 22) ak005x1905)) (.mul (.var 23) ak005x1914))))) (.mul (.var 25) (.neg (.add ak005x1936 (.add (.add (.mul (.var 21) ak005x1824) (.mul (.var 22) ak005x1933)) (.mul (.var 23) ak005x1942)))))
private def ak005x1960 : E := .add (.add ak005x1781 ak005x1899) ak005x1940
private def ak005x1963 : E := .add (.add (.add (.mul (.var 15) ak005x1844) (.mul (.var 16) ak005x1853)) (.mul (.var 17) ak005x1857)) (.add (.add (.mul (.var 18) ak005x1853) (.mul (.var 19) (.add (.add ak005x1779 ak005x1897) ak005x1931))) (.mul (.var 20) ak005x1960))
private def ak005x1968 : E := .mul (.num 1) (.var 13)
private def ak005x1969 : E := .add (.add ak005x1787 ak005x1904) ak005x1968
private def ak005x1975 : E := .add ak005x1948 (.mul (.var 26) (.neg (.add ak005x1963 (.add (.add (.mul (.var 21) ak005x1857) (.mul (.var 22) ak005x1960)) (.mul (.var 23) ak005x1969)))))
private def ak005x1986 : E := .add (.add (.add (.mul (.var 15) ak005x850) (.mul (.var 16) ak005x866)) (.mul (.var 17) ak005x873)) (.add (.add (.mul (.var 18) ak005x866) (.mul (.var 19) ak005x897)) (.mul (.var 20) ak005x904))
private def ak005x1993 : E := .neg (.add ak005x1986 (.add (.add (.mul (.var 21) ak005x873) (.mul (.var 22) ak005x904)) (.mul (.var 23) ak005x915)))
private def ak005x2004 : E := .add (.add (.add (.mul (.var 15) ak005x1774) (.mul (.var 16) ak005x1788)) (.mul (.var 17) ak005x1798)) (.add (.add (.mul (.var 18) ak005x1788) (.mul (.var 19) ak005x1905)) (.mul (.var 20) ak005x1914))
private def ak005x2009 : E := .mul (.num 0) ak005x366
private def ak005x2026 : E := .add (.add (.add (.mul (.var 15) ak005x1813) (.mul (.var 16) ak005x1824)) (.mul (.var 17) ak005x1833)) (.add (.add (.mul (.var 18) ak005x1824) (.mul (.var 19) ak005x1933)) (.mul (.var 20) ak005x1942))
private def ak005x2037 : E := .add (.mul (.var 24) (.neg (.add ak005x2004 (.add (.add (.mul (.var 21) ak005x1798) (.mul (.var 22) ak005x1914)) (.mul (.var 23) (.add (.add ak005x1865 ak005x1913) ak005x2009)))))) (.mul (.var 25) (.neg (.add ak005x2026 (.add (.add (.mul (.var 21) ak005x1833) (.mul (.var 22) ak005x1942)) (.mul (.var 23) (.add (.add ak005x1797 ak005x1968) ak005x2009))))))
private def ak005x2048 : E := .add (.add (.add (.mul (.var 15) ak005x1848) (.mul (.var 16) ak005x1857)) (.mul (.var 17) ak005x1866)) (.add (.add (.mul (.var 18) ak005x1857) (.mul (.var 19) ak005x1960)) (.mul (.var 20) ak005x1969))
private def ak005x2059 : E := .mul (.var 26) (.neg (.add ak005x2048 (.add (.add (.mul (.var 21) ak005x1866) (.mul (.var 22) ak005x1969)) (.mul (.var 23) (.add (.add ak005x1797 ak005x1913) (.mul (.num 1) ak005x366))))))
private def ak005x2060 : E := .add ak005x2037 ak005x2059
private def ak005x2071 : E := .add (.add (.add (.mul (.var 15) ak005x857) (.mul (.var 16) ak005x873)) (.mul (.var 17) ak005x885)) (.add (.add (.mul (.var 18) ak005x873) (.mul (.var 19) ak005x904)) (.mul (.var 20) ak005x915))
private def ak005x2078 : E := .neg (.add ak005x2071 (.add (.add (.mul (.var 21) ak005x885) (.mul (.var 22) ak005x915)) (.mul (.var 23) ak005x930)))
private def ak005x2083 : E := .add (.add (.mul ak005x1872 (.var 27)) (.mul ak005x1975 (.var 28))) (.mul ak005x2060 (.var 29))
private def ak005x2094 : E := .add (.add (.add (.mul (.var 15) ak005x986) (.mul (.var 16) ak005x992)) (.mul (.var 17) ak005x999)) (.add (.add (.mul (.var 18) ak005x992) (.mul (.var 19) ak005x1008)) (.mul (.var 20) ak005x1015))
private def ak005x2101 : E := .neg (.add ak005x2094 (.add (.add (.mul (.var 21) ak005x999) (.mul (.var 22) ak005x1015)) (.mul (.var 23) ak005x1027)))
private def ak005x2104 : E := .divN (.neg (.num 1)) 5
private def ak005x2110 : E := .mul (.num 2) (.num 0)
private def ak005x2111 : E := .mul ak005x2110 (.var 2)
private def ak005x2114 : E := .mul ak005x1761 (.var 2)
private def ak005x2117 : E := .add (.mul (.add (.mul (.num 0) (.var 0)) (.mul (.num 2) (.add (.mul ak005x2104 (.var 1)) ak005x1761))) (.var 0)) (.mul (.num 3) (.add (.mul (.add ak005x1759 ak005x2111) (.var 1)) ak005x2114))
private def ak005x2120 : E := .mul (.mul (.num 3) (.num 0)) (.var 2)
private def ak005x2123 : E := .mul ak005x2120 (.var 2)
private def ak005x2131 : E := .add (.mul ak005x2117 (.var 0)) (.mul (.num 2) (.add (.mul (.add (.mul (.add ak005x1759 ak005x2120) (.var 1)) ak005x2123) (.var 1)) (.mul (.mul (.mul ak005x2104 (.var 2)) (.var 2)) (.var 2))))
private def ak005x2145 : E := .add (.mul (.add (.mul (.add (.mul (.add ak005x1759 (.mul (.mul (.num 2) ak005x2104) (.var 2))) (.var 1)) ak005x2123) (.var 1)) (.mul (.mul ak005x2111 (.var 2)) (.var 2))) (.var 1)) (.mul (.mul ak005x2114 (.var 2)) (.var 2))
private def ak005x2146 : E := .add (.mul ak005x2131 (.var 0)) ak005x2145
private def ak005x2156 : E := .divN (.neg (.add (.add (.mul (.pow (.var 0) 3) (.var 1)) (.mul (.pow (.var 1) 3) (.var 2))) (.mul (.pow (.var 2) 3) (.var 0)))) 2
private def ak005x2160 : E := .mul (.var 1) ak005x2104
private def ak005x2162 : E := .mul (.var 2) (.num 0)
private def ak005x2163 : E := .add (.add (.mul (.var 0) ak005x2110) ak005x2160) ak005x2162
private def ak005x2166 : E := .mul (.var 1) (.num 0)
private def ak005x2167 : E := .add (.mul (.var 0) ak005x2104) ak005x2166
private def ak005x2168 : E := .add ak005x2167 ak005x2162
private def ak005x2171 : E := .mul (.var 0) (.num 0)
private def ak005x2172 : E := .add ak005x2171 ak005x2166
private def ak005x2173 : E := .add ak005x2172 ak005x2162
private def ak005x2174 : E := .mul (.var 2) ak005x2173
private def ak005x2175 : E := .add (.add (.mul (.var 0) ak005x2163) (.mul (.var 1) ak005x2168)) ak005x2174
private def ak005x2176 : E := .mul (.var 0) ak005x2173
private def ak005x2179 : E := .mul (.var 2) ak005x2104
private def ak005x2180 : E := .add (.add ak005x2171 (.mul (.var 1) ak005x2110)) ak005x2179
private def ak005x2184 : E := .add (.add ak005x2171 ak005x2160) ak005x2162
private def ak005x2186 : E := .add (.add ak005x2176 (.mul (.var 1) ak005x2180)) (.mul (.var 2) ak005x2184)
private def ak005x2187 : E := .add ak005x2172 ak005x2179
private def ak005x2189 : E := .mul (.var 1) ak005x2173
private def ak005x2192 : E := .add ak005x2167 (.mul (.var 2) ak005x2110)
private def ak005x2194 : E := .add (.add (.mul (.var 0) ak005x2187) ak005x2189) (.mul (.var 2) ak005x2192)
private def ak005x2198 : E := .add (.add ak005x2176 (.mul (.var 1) ak005x2184)) ak005x2174
private def ak005x2200 : E := .sub (.mul ak005x2186 ak005x2194) (.mul ak005x2198 ak005x2198)
private def ak005x2204 : E := .add (.add (.mul (.var 0) ak005x2168) ak005x2189) ak005x2174
private def ak005x2207 : E := .add (.add ak005x2176 ak005x2189) (.mul (.var 2) ak005x2187)
private def ak005x2208 : E := .mul ak005x2198 ak005x2207
private def ak005x2210 : E := .sub ak005x2208 (.mul ak005x2204 ak005x2194)
private def ak005x2213 : E := .mul ak005x2204 ak005x2198
private def ak005x2215 : E := .sub ak005x2213 (.mul ak005x2186 ak005x2207)
private def ak005x2219 : E := .mul (.pow .radical 2) (.neg (.add (.add (.mul ak005x2175 ak005x2200) (.mul ak005x2204 ak005x2210)) (.mul ak005x2207 ak005x2215)))
private def ak005x2235 : E := .sub (.mul (.mul (.mul (.num 5) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.add (.add (.mul (.pow (.var 0) 5) (.var 2)) (.mul (.pow (.var 1) 5) (.var 0))) (.mul (.pow (.var 2) 5) (.var 1)))
private def ak005x2240 : E := .mul ak005x2215 ak005x2173
private def ak005x2243 : E := .sub ak005x2208 (.mul ak005x2194 ak005x2204)
private def ak005x2247 : E := .sub (.mul ak005x2194 ak005x2175) (.mul ak005x2207 ak005x2207)
private def ak005x2250 : E := .mul ak005x2207 ak005x2204
private def ak005x2252 : E := .sub ak005x2250 (.mul ak005x2198 ak005x2175)
private def ak005x2253 : E := .mul ak005x2252 ak005x2173
private def ak005x2257 : E := .sub ak005x2213 (.mul ak005x2207 ak005x2186)
private def ak005x2258 : E := .mul ak005x2257 ak005x2173
private def ak005x2260 : E := .sub ak005x2250 (.mul ak005x2175 ak005x2198)
private def ak005x2261 : E := .mul ak005x2260 ak005x2173
private def ak005x2265 : E := .sub (.mul ak005x2175 ak005x2186) (.mul ak005x2204 ak005x2204)
private def ak005x2268 : E := .add (.add (.add (.add (.mul ak005x2200 ak005x2163) (.mul ak005x2210 ak005x2168)) ak005x2240) (.add (.add (.mul ak005x2243 ak005x2168) (.mul ak005x2247 ak005x2173)) ak005x2253)) (.add (.add ak005x2258 ak005x2261) (.mul ak005x2265 ak005x2187))
private def ak005x2272 : E := .mul ak005x2210 ak005x2173
private def ak005x2275 : E := .mul ak005x2243 ak005x2173
private def ak005x2285 : E := .add (.add (.add (.add (.mul ak005x2200 ak005x2168) ak005x2272) ak005x2240) (.add (.add ak005x2275 (.mul ak005x2247 ak005x2180)) (.mul ak005x2252 ak005x2184))) (.add (.add ak005x2258 (.mul ak005x2260 ak005x2184)) (.mul ak005x2265 ak005x2173))
private def ak005x2301 : E := .add (.add (.add (.add (.mul ak005x2200 ak005x2173) ak005x2272) (.mul ak005x2215 ak005x2187)) (.add (.add ak005x2275 (.mul ak005x2247 ak005x2184)) ak005x2253)) (.add (.add (.mul ak005x2257 ak005x2187) ak005x2261) (.mul ak005x2265 ak005x2192))
private def ak005x2304 : E := .add (.add (.mul (.neg ak005x2268) ak005x2200) (.mul (.neg ak005x2285) ak005x2210)) (.mul (.neg ak005x2301) ak005x2215)
private def ak005x2310 : E := .add (.add (.mul (.neg ak005x2268) ak005x2243) (.mul (.neg ak005x2285) ak005x2247)) (.mul (.neg ak005x2301) ak005x2252)
private def ak005x2317 : E := .add (.add (.mul (.neg ak005x2268) ak005x2257) (.mul (.neg ak005x2285) ak005x2260)) (.mul (.neg ak005x2301) ak005x2265)
private def ak005x2320 : E := .mul (.pow .radical 6) (.add (.add (.mul (.neg ak005x2268) ak005x2304) (.mul (.neg ak005x2285) ak005x2310)) (.mul (.neg ak005x2301) ak005x2317))
private def ak005x2330 : E := .sub (.mul (.mul (.mul (.num 10) (.var 0)) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 0) 4)) (.var 2)) (.pow (.var 1) 5))
private def ak005x2332 : E := .mul (.mul (.num 2) (.var 1)) (.var 2)
private def ak005x2334 : E := .mul (.mul (.num 2) (.var 2)) (.var 0)
private def ak005x2346 : E := .sub (.mul (.mul (.mul (.num 10) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 0) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 1) 4)) (.var 0)) (.pow (.var 2) 5))
private def ak005x2347 : E := .mul (.pow (.var 1) 2) (.pow (.var 2) 2)
private def ak005x2359 : E := .sub (.mul (.mul (.mul (.num 10) (.var 2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 2) 4)) (.var 1)) (.pow (.var 0) 5))
private def ak005x2360 : E := .mul (.pow (.var 0) 2) (.pow (.var 1) 2)
private def ak005x2364 : E := .add (.add (.mul ak005x2330 (.sub (.mul ak005x2332 ak005x2334) (.mul (.pow (.var 1) 2) (.pow (.var 1) 2)))) (.mul ak005x2346 (.sub ak005x2347 (.mul (.pow (.var 0) 2) ak005x2334)))) (.mul ak005x2359 (.sub ak005x2360 (.mul ak005x2332 (.pow (.var 2) 2))))
private def ak005x2369 : E := .mul ak005x275 (.var 1)
private def ak005x2375 : E := .mul (.pow (.var 2) 2) (.pow (.var 0) 2)
private def ak005x2379 : E := .add (.add (.mul ak005x2330 (.sub ak005x2347 (.mul ak005x2334 (.pow (.var 0) 2)))) (.mul ak005x2346 (.sub (.mul ak005x2334 ak005x2369) (.mul (.pow (.var 2) 2) (.pow (.var 2) 2))))) (.mul ak005x2359 (.sub ak005x2375 (.mul (.pow (.var 1) 2) ak005x2369)))
private def ak005x2393 : E := .add (.add (.mul ak005x2330 (.sub ak005x2360 (.mul (.pow (.var 2) 2) ak005x2332))) (.mul ak005x2346 (.sub ak005x2375 (.mul ak005x2369 (.pow (.var 1) 2))))) (.mul ak005x2359 (.sub (.mul ak005x2369 ak005x2332) (.mul (.pow (.var 0) 2) (.pow (.var 0) 2))))
private def ak005x2397 : E := .mul (.num 9) (.divN (.add (.add (.mul ak005x2330 ak005x2364) (.mul ak005x2346 ak005x2379)) (.mul ak005x2359 ak005x2393)) 11)
private def ak005x2399 : E := .mul (.pow .radical 4) ak005x2304
private def ak005x2402 : E := .mul (.num 3) (.mul (.divN (.num 1) 1) ak005x2364)
private def ak005x2403 : E := .mul (.pow .radical 4) ak005x2310
private def ak005x2405 : E := .mul (.num 3) (.mul (.divN (.num 1) 1) ak005x2379)
private def ak005x2406 : E := .mul (.pow .radical 4) ak005x2317
private def ak005x2408 : E := .mul (.num 3) (.mul (.divN (.num 1) 1) ak005x2393)
private def ak005x2414 : E := .add (.add (.mul (.var 0) ak005x2204) (.mul (.var 1) ak005x2186)) (.mul (.var 2) ak005x2198)
private def ak005x2420 : E := .add (.add (.mul (.var 0) ak005x2207) (.mul (.var 1) ak005x2198)) (.mul (.var 2) ak005x2194)
private def ak005x2423 : E := .mul (.pow .radical 3) (.sub (.mul ak005x2414 (.neg ak005x2301)) (.mul ak005x2420 (.neg ak005x2285)))
private def ak005x2425 : E := .divN (.neg .radical) 35
private def ak005x2430 : E := .add (.add (.mul (.var 0) (.pow (.var 0) 2)) (.mul (.var 1) ak005x2332)) (.mul (.var 2) (.pow (.var 1) 2))
private def ak005x2436 : E := .add (.add (.mul (.var 0) (.pow (.var 2) 2)) (.mul (.var 1) (.pow (.var 1) 2))) (.mul (.var 2) ak005x2334)
private def ak005x2440 : E := .mul (.num 3) (.mul ak005x2425 (.sub (.mul ak005x2430 ak005x2359) (.mul ak005x2436 ak005x2346)))
private def ak005x2446 : E := .add (.add (.mul (.var 0) ak005x2175) (.mul (.var 1) ak005x2204)) (.mul (.var 2) ak005x2207)
private def ak005x2449 : E := .mul (.pow .radical 3) (.sub (.mul ak005x2420 (.neg ak005x2268)) (.mul ak005x2446 (.neg ak005x2301)))
private def ak005x2455 : E := .add (.add (.mul (.var 0) ak005x2369) (.mul (.var 1) (.pow (.var 0) 2))) (.mul (.var 2) (.pow (.var 2) 2))
private def ak005x2459 : E := .mul (.num 3) (.mul ak005x2425 (.sub (.mul ak005x2436 ak005x2330) (.mul ak005x2455 ak005x2359)))
private def ak005x2463 : E := .mul (.pow .radical 3) (.sub (.mul ak005x2446 (.neg ak005x2285)) (.mul ak005x2414 (.neg ak005x2268)))
private def ak005x2468 : E := .mul (.num 3) (.mul ak005x2425 (.sub (.mul ak005x2455 ak005x2346) (.mul ak005x2430 ak005x2330)))
private def ak005x2469 : E := .mul (.num 0) ak005x2104
private def ak005x2470 : E := .mul (.num 1) (.num 0)
private def ak005x2471 : E := .add ak005x2469 ak005x2470
private def ak005x2472 : E := .mul (.num 0) (.num 0)
private def ak005x2473 : E := .add ak005x2471 ak005x2472
private def ak005x2475 : E := .add ak005x2472 ak005x2470
private def ak005x2476 : E := .add ak005x2475 ak005x2472
private def ak005x2477 : E := .mul ak005x2210 ak005x2476
private def ak005x2479 : E := .mul ak005x2215 ak005x2476
private def ak005x2481 : E := .mul ak005x2243 ak005x2476
private def ak005x2482 : E := .mul (.num 1) ak005x2110
private def ak005x2487 : E := .mul (.num 1) ak005x2104
private def ak005x2489 : E := .add (.add ak005x2472 ak005x2487) ak005x2472
private def ak005x2492 : E := .add (.add (.add (.mul ak005x2200 ak005x2473) ak005x2477) ak005x2479) (.add (.add ak005x2481 (.mul ak005x2247 (.add (.add ak005x2472 ak005x2482) ak005x2469))) (.mul ak005x2252 ak005x2489))
private def ak005x2493 : E := .mul ak005x2257 ak005x2476
private def ak005x2499 : E := .neg (.add ak005x2492 (.add (.add ak005x2493 (.mul ak005x2260 ak005x2489)) (.mul ak005x2265 ak005x2476)))
private def ak005x2500 : E := .add ak005x2472 ak005x2472
private def ak005x2501 : E := .add ak005x2500 ak005x2470
private def ak005x2503 : E := .mul ak005x2210 ak005x2501
private def ak005x2505 : E := .add ak005x2500 ak005x2487
private def ak005x2508 : E := .mul ak005x2243 ak005x2501
private def ak005x2510 : E := .add (.add ak005x2472 ak005x2469) ak005x2470
private def ak005x2513 : E := .mul ak005x2252 ak005x2501
private def ak005x2517 : E := .mul ak005x2260 ak005x2501
private def ak005x2519 : E := .add ak005x2469 ak005x2472
private def ak005x2523 : E := .add (.add (.add (.add (.mul ak005x2200 ak005x2501) ak005x2503) (.mul ak005x2215 ak005x2505)) (.add (.add ak005x2508 (.mul ak005x2247 ak005x2510)) ak005x2513)) (.add (.add (.mul ak005x2257 ak005x2505) ak005x2517) (.mul ak005x2265 (.add ak005x2519 ak005x2482)))
private def ak005x2528 : E := .add ak005x2475 ak005x2469
private def ak005x2533 : E := .mul ak005x2252 ak005x2476
private def ak005x2537 : E := .mul ak005x2260 ak005x2476
private def ak005x2539 : E := .mul (.num 0) ak005x2110
private def ak005x2543 : E := .add (.add (.add (.add (.mul ak005x2200 ak005x2476) ak005x2477) (.mul ak005x2215 ak005x2528)) (.add (.add ak005x2481 (.mul ak005x2247 ak005x2489)) ak005x2533)) (.add (.add (.mul ak005x2257 ak005x2528) ak005x2537) (.mul ak005x2265 (.add ak005x2471 ak005x2539)))
private def ak005x2545 : E := .add ak005x2519 ak005x2470
private def ak005x2548 : E := .mul ak005x2215 ak005x2501
private def ak005x2556 : E := .add (.add (.add (.mul ak005x2200 ak005x2545) ak005x2503) ak005x2548) (.add (.add ak005x2508 (.mul ak005x2247 (.add (.add ak005x2472 ak005x2539) ak005x2487))) (.mul ak005x2252 ak005x2510))
private def ak005x2557 : E := .mul ak005x2257 ak005x2501
private def ak005x2563 : E := .neg (.add ak005x2556 (.add (.add ak005x2557 (.mul ak005x2260 ak005x2510)) (.mul ak005x2265 ak005x2501)))
private def ak005x2577 : E := .add (.add (.add (.mul ak005x2200 (.add (.add ak005x2539 ak005x2469) ak005x2470)) (.mul ak005x2210 ak005x2545)) ak005x2548) (.add (.add (.mul ak005x2243 ak005x2545) (.mul ak005x2247 ak005x2501)) ak005x2513)
private def ak005x2582 : E := .neg (.add ak005x2577 (.add (.add ak005x2557 ak005x2517) (.mul ak005x2265 ak005x2505)))
private def ak005x2594 : E := .add (.add (.add (.mul ak005x2200 (.add (.add ak005x2539 ak005x2487) ak005x2472)) (.mul ak005x2210 ak005x2473)) ak005x2479) (.add (.add (.mul ak005x2243 ak005x2473) (.mul ak005x2247 ak005x2476)) ak005x2533)
private def ak005x2599 : E := .neg (.add ak005x2594 (.add (.add ak005x2493 ak005x2537) (.mul ak005x2265 ak005x2528)))
private def ak005x2603 : E := .add (.mul ak005x2446 (.sub (.mul ak005x2499 (.neg ak005x2523)) (.mul (.neg ak005x2543) ak005x2563))) (.mul ak005x2414 (.sub (.mul (.neg ak005x2543) ak005x2582) (.mul ak005x2599 (.neg ak005x2523))))
private def ak005x2614 : E := .mul (.mul (.neg (.num 351)) ak005x2156) ak005x2235
private def ak005x2616 : E := .add (.mul (.neg (.num 1)) (.mul (.pow .radical 6) (.add ak005x2603 (.mul ak005x2420 (.sub (.mul ak005x2599 ak005x2563) (.mul ak005x2499 ak005x2582)))))) (.mul ak005x2614 (.var 0))
private def ak005x2626 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak005x2330 (.mul (.mul (.num 2) ak005x2455) ak005x2430)) (.mul ak005x2346 (.pow ak005x2455 2))) (.mul ak005x2359 (.pow ak005x2436 2)))
private def ak005x2627 : E := .mul (.num 9) ak005x2626
private def ak005x2628 : E := .add ak005x2470 ak005x2472
private def ak005x2629 : E := .add ak005x2628 ak005x2472
private def ak005x2631 : E := .mul ak005x2210 ak005x2629
private def ak005x2633 : E := .add ak005x2628 ak005x2469
private def ak005x2636 : E := .mul ak005x2243 ak005x2629
private def ak005x2638 : E := .add (.add ak005x2470 ak005x2469) ak005x2472
private def ak005x2641 : E := .mul ak005x2252 ak005x2629
private def ak005x2645 : E := .mul ak005x2260 ak005x2629
private def ak005x2647 : E := .add ak005x2487 ak005x2472
private def ak005x2651 : E := .add (.add (.add (.add (.mul ak005x2200 ak005x2629) ak005x2631) (.mul ak005x2215 ak005x2633)) (.add (.add ak005x2636 (.mul ak005x2247 ak005x2638)) ak005x2641)) (.add (.add (.mul ak005x2257 ak005x2633) ak005x2645) (.mul ak005x2265 (.add ak005x2647 ak005x2539)))
private def ak005x2654 : E := .add ak005x2647 ak005x2472
private def ak005x2657 : E := .mul ak005x2215 ak005x2629
private def ak005x2665 : E := .add (.add (.add (.mul ak005x2200 ak005x2654) ak005x2631) ak005x2657) (.add (.add ak005x2636 (.mul ak005x2247 (.add (.add ak005x2470 ak005x2539) ak005x2469))) (.mul ak005x2252 ak005x2638))
private def ak005x2666 : E := .mul ak005x2257 ak005x2629
private def ak005x2672 : E := .neg (.add ak005x2665 (.add (.add ak005x2666 (.mul ak005x2260 ak005x2638)) (.mul ak005x2265 ak005x2629)))
private def ak005x2686 : E := .add (.add (.add (.mul ak005x2200 (.add (.add ak005x2482 ak005x2469) ak005x2472)) (.mul ak005x2210 ak005x2654)) ak005x2657) (.add (.add (.mul ak005x2243 ak005x2654) (.mul ak005x2247 ak005x2629)) ak005x2641)
private def ak005x2691 : E := .neg (.add ak005x2686 (.add (.add ak005x2666 ak005x2645) (.mul ak005x2265 ak005x2633)))
private def ak005x2696 : E := .add (.mul ak005x2446 (.sub (.mul ak005x2563 (.neg ak005x2651)) (.mul (.neg ak005x2523) ak005x2672))) (.mul ak005x2414 (.sub (.mul (.neg ak005x2523) ak005x2691) (.mul ak005x2582 (.neg ak005x2651))))
private def ak005x2705 : E := .add (.mul (.neg (.num 1)) (.mul (.pow .radical 6) (.add ak005x2696 (.mul ak005x2420 (.sub (.mul ak005x2582 ak005x2672) (.mul ak005x2563 ak005x2691)))))) (.mul ak005x2614 (.var 1))
private def ak005x2714 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak005x2330 (.pow ak005x2455 2)) (.mul ak005x2346 (.mul (.mul (.num 2) ak005x2430) ak005x2436))) (.mul ak005x2359 (.pow ak005x2430 2)))
private def ak005x2715 : E := .mul (.num 9) ak005x2714
private def ak005x2724 : E := .add (.mul ak005x2446 (.sub (.mul ak005x2672 (.neg ak005x2543)) (.mul (.neg ak005x2651) ak005x2499))) (.mul ak005x2414 (.sub (.mul (.neg ak005x2651) ak005x2599) (.mul ak005x2691 (.neg ak005x2543))))
private def ak005x2733 : E := .add (.mul (.neg (.num 1)) (.mul (.pow .radical 6) (.add ak005x2724 (.mul ak005x2420 (.sub (.mul ak005x2691 ak005x2499) (.mul ak005x2672 ak005x2599)))))) (.mul ak005x2614 (.var 2))
private def ak005x2741 : E := .mul (.divN (.num 1) 1) (.add (.add (.mul ak005x2330 (.pow ak005x2436 2)) (.mul ak005x2346 (.pow ak005x2430 2))) (.mul ak005x2359 (.mul (.mul (.num 2) ak005x2436) ak005x2455)))
private def ak005x2742 : E := .mul (.num 9) ak005x2741
end OAI.NumberTheory.Beal.Klein.Pack

-- OAI.NumberTheory.Beal.Klein.PhysicalCovariance
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein
open Mat Pack
private def cong (X : Mat ℝ) (g : ℝ) (M : Mat ℝ) :=
  (X.transpose * M * X).scale g
private def dual (X : Mat ℝ) (g : ℝ) (w : Vec ℝ) :=
  (X.transpose.mulVec w).scale g
section
variable (X : Mat ℝ) (g t : ℝ) (M : Mat ℝ) (v w : Vec ℝ)
private lemma dual_dot :
    (dual X g v).dot w = g * v.dot (X.mulVec w) := by
  rw [dual, Vec.scale_dot, dot_mulVec]
private lemma cong_apply :
    (cong X g M).mulVec v = dual X g (M.mulVec (X.mulVec v)) := by
  simp [cong, dual, scale_mulVec, ← mulVec_mulVec]
private lemma cross_dual :
    X.mulVec ((dual X g v).cross (dual X t w)) =
      (v.cross w).scale (g*t*X.det) := by
  rw [dual, dual, Vec.scale_cross, Vec.cross_scale, mulVec_cross, adj_transpose,
    transpose_transpose, mulVec_scale, mulVec_scale, mulVec_mulVec, mul_adj_self, scale_mulVec,
    one_mulVec, Vec.scale_scale, Vec.scale_scale, mul_assoc]
private lemma sandwich :
    X * (cong X g M).adj * X.transpose =
      M.adj.scale (g^2 * X.det^2) := by
  rw [cong, adj_scale, adj_mul, adj_mul, mul_scale, scale_mul, ← mul_assoc, mul_adj_self,
    scale_mul, scale_mul, one_mul, mul_assoc, adj_mul_self, mul_scale, det_transpose,
    mul_one, scale_scale, scale_scale]
  congr 1
  ring
private lemma adj_dual :
    X.mulVec ((cong X g M).adj.mulVec (dual X t w)) =
      (M.adj.mulVec w).scale (t * (g^2 * X.det^2)) := by
  rw [dual, mulVec_scale, mulVec_scale, mulVec_mulVec, mulVec_mulVec, sandwich,
    scale_mulVec, Vec.scale_scale]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma dot_left (A B C : Mat ℝ) :
    (A * B).transpose.dot C = A.transpose.dot (B * C) := by
  exact (E.equal (⟨[.slot 9, .slot 9, .slot 9], 256⟩) (env (mat A ++ mat B ++ mat C)) ak005x88 ak005x150 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma dot_right (A B C : Mat ℝ) :
    (A * B).transpose.dot C = B.transpose.dot (C * A) := by
  exact (E.equal (⟨[.slot 9, .slot 9, .slot 9], 256⟩) (env (mat A ++ mat B ++ mat C)) ak005x88 ak005x212 (by decide +kernel))
private lemma dot_scale (A B : Mat ℝ) (s : ℝ) :
    A.dot (B.scale s) = s * A.dot B := by
  simp [dot, Vec.dot_scale, mul_add]
private lemma scale_dot (A B : Mat ℝ) (s : ℝ) :
    (A.scale s).dot B = s * A.dot B := by
  simp [dot, Vec.scale_dot, mul_add]
private lemma mixed_det (N : Mat ℝ) :
    (cong X g M).adj.transpose.dot (cong X g N) =
      g^3 * X.det^2 * M.adj.transpose.dot N := by
  change (cong X g M).adj.transpose.dot ((X.transpose * N * X).scale g) = _
  rw [dot_scale, ← dot_right, ← dot_left, sandwich, transpose_scale, scale_dot]
  ring
private lemma vec_ext {a b : Vec ℝ} (h : ∀ v, a.dot v = b.dot v) : a = b := by
  apply Vec.ext
  · simpa [Vec.dot] using h .e1
  · simpa [Vec.dot] using h .e2
  · simpa [Vec.dot] using h .e3
private lemma mat_ext {A B : Mat ℝ} (h : ∀ v, A.mulVec v = B.mulVec v) : A = B := by
  apply Mat.ext
  · simpa using h .e1
  · simpa using h .e2
  · simpa using h .e3
end
namespace Form
private def tensorPlan : Plan :=
  let x := [0,1,1,2,2,2,3,3,3,3,4,4,4,4,4]
  let y := [4,3,4,2,3,4,1,2,3,4,0,1,2,3,4]
  let cu := [0,1,1,0,1,1]
  let cv := [1,0,1,1,0,1]
  let cw := [1,1,0,1,1,0]
  let z := fun n => List.replicate n 0
  ⟨[.slot 15, .slot 3, .slot 3,
    .place 2 2 (x ++ cu), .place 2 2 (y ++ cu), skip (z 15 ++ cu ++ [1,1]),
    .place 2 2 (x ++ cv), .place 2 2 (y ++ cv), skip (z 15 ++ cv ++ z 3 ++ [1,1]),
    skip (x ++ z 6 ++ [1,0,0,1]), skip (y ++ z 6 ++ [0,1,0,0,1]),
    skip (z 15 ++ cw ++ z 6 ++ [1,1]), skip []], 4096⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck0 : E.check tensorPlan none ak005x451 ak005x582 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck1 : E.check tensorPlan none ak005x675 ak005x696 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck2 : E.check tensorPlan none ak005x757 ak005x778 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck3 : E.check tensorPlan none ak005x675 ak005x784 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck4 : E.check tensorPlan none ak005x969 ak005x975 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck5 : E.check tensorPlan none ak005x1036 ak005x1042 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck6 : E.check tensorPlan none ak005x757 ak005x1048 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck7 : E.check tensorPlan none ak005x1036 ak005x1054 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem tensorCheck8 : E.check tensorPlan none ak005x1117 ak005x1123 = true := by decide +kernel
private def changeBasis (A : Form ℝ) (X : Mat ℝ) (g : ℝ) :=
  (A.pull X).scale g
section
variable (A : Form ℝ) (X : Mat ℝ) (g : ℝ) (u v : Vec ℝ)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent0 :
    ((A.changeBasis X g).pair u v).a.x =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).a.x := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x451 ak005x582 tensorCheck0
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent1 :
    ((A.changeBasis X g).pair u v).a.y =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).a.y := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x675 ak005x696 tensorCheck1
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent2 :
    ((A.changeBasis X g).pair u v).a.z =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).a.z := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x757 ak005x778 tensorCheck2
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent3 :
    ((A.changeBasis X g).pair u v).b.x =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).b.x := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x675 ak005x784 tensorCheck3
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent4 :
    ((A.changeBasis X g).pair u v).b.y =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).b.y := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x969 ak005x975 tensorCheck4
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent5 :
    ((A.changeBasis X g).pair u v).b.z =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).b.z := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x1036 ak005x1042 tensorCheck5
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent6 :
    ((A.changeBasis X g).pair u v).c.x =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).c.x := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x757 ak005x1048 tensorCheck6
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent7 :
    ((A.changeBasis X g).pair u v).c.y =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).c.y := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x1036 ak005x1054 tensorCheck7
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2900000 in
private lemma pairComponent8 :
    ((A.changeBasis X g).pair u v).c.z =
      (cong X g (A.pair (X.mulVec u) (X.mulVec v))).c.z := by
  exact E.equal tensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) ak005x1117 ak005x1123 tensorCheck8
private lemma pair_change :
    (A.changeBasis X g).pair u v =
      cong X g (A.pair (X.mulVec u) (X.mulVec v)) := by
  apply Mat.ext <;> apply Vec.ext
  · exact pairComponent0 A X g u v
  · exact pairComponent1 A X g u v
  · exact pairComponent2 A X g u v
  · exact pairComponent3 A X g u v
  · exact pairComponent4 A X g u v
  · exact pairComponent5 A X g u v
  · exact pairComponent6 A X g u v
  · exact pairComponent7 A X g u v
  · exact pairComponent8 A X g u v
private lemma eval_change (w x : Vec ℝ) :
    (A.changeBasis X g).eval u v w x =
      g * A.eval (X.mulVec u) (X.mulVec v) (X.mulVec w) (X.mulVec x) := by
  rw [eval, pair_change, cong_apply, dual_dot, eval]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma q_eval :
    A.q u = A.eval u u u u / 2 := by
  exact (E.equal (⟨[deg 4, deg 4, skip [1,1], .slot 15], 512⟩) (env (vec u ++ form A)) ak005x1177 ak005x1280 (by decide +kernel))
private lemma q_change :
    (A.changeBasis X g).q u = g * A.q (X.mulVec u) := by
  rw [q_eval, q_eval, eval_change, mul_div_assoc]
private lemma pull_change (Y : Mat ℝ) :
    (A.changeBasis X g).pull Y = A.changeBasis (X*Y) g := by
  rw [pull]
  simp only [q_change, eval_change]
  rfl
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma pull_scalar (r : ℝ) :
    A.pull (Mat.scale r 1) = A.scale (r^4) := by
  exact (Form.ext
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1335 ak005x1337 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1427 ak005x1428 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1432 ak005x1433 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1447 ak005x1448 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1452 ak005x1453 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1465 ak005x1466 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1501 ak005x1502 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1506 ak005x1507 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1521 ak005x1522 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1554 ak005x1555 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1586 ak005x1587 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1658 ak005x1659 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1673 ak005x1674 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1709 ak005x1710 (by decide +kernel))
    (E.equal (⟨[.slot 15, skip []], 16⟩) (env (form A ++ [r])) ak005x1756 ak005x1757 (by decide +kernel)))
private lemma change_scale (r : ℝ) :
    A.changeBasis (X.scale r) g = (A.changeBasis X g).scale (r^4) := by
  simpa only [pull_scalar, mul_scale, mul_one] using
    (A.pull_change X g (Mat.scale r 1)).symm
private lemma scale_scale (r : ℝ) :
    (A.scale g).scale r = A.scale (r*g) := by
  simp [scale, map, mul_assoc]
private lemma scale_inj {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (scale r) := by
  apply Function.LeftInverse.injective (g := scale r⁻¹)
  intro B
  rw [scale_scale, inv_mul_cancel₀ hr]
  simp [scale, map]
end
section
variable {R : Type} [CommRing R]
private def contractVec (A : Form R) (S : Mat R) (u : Vec R) : Vec R :=
  (A.partials u).map (fun P => -(S.dot P))
private def contract (A : Form R) (S : Mat R) : Mat R :=
  ⟨A.contractVec S .e1, A.contractVec S .e2, A.contractVec S .e3⟩
private def N (A : Form R) (u : Vec R) : Mat R :=
  A.contract (A.M u).adj.transpose
private def d (A : Form R) (u : Vec R) : Vec R := (A.M u).mulVec u
private def kCol (A : Form R) (u : Vec R) : Vec R := (A.M u).adj.mulVec (A.g3 u)
private def wCol (A : Form R) (u : Vec R) : Vec R := (A.d u).cross (A.g3 u)
private def extra (A : Form R) (u : Vec R) : Vec R := (A.N u).adj.mulVec (A.d u)
private def lCol (A : Form R) (u : Vec R) : Vec R :=
  (A.extra u).scale (-1) + u.scale (-351*A.q u*A.h u)
end
section
variable (A : Form ℝ) (X : Mat ℝ) (g : ℝ) (u : Vec ℝ)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma contract_apply (S : Mat ℝ) :
    (A.contract S).mulVec u = A.contractVec S u := by
  exact (Vec.ext
    (E.equal (⟨[.slot 15, .slot 9, .slot 3], 512⟩) (env (form A ++ mat S ++ vec u)) ak005x1872 ak005x1890 (by decide +kernel))
    (E.equal (⟨[.slot 15, .slot 9, .slot 3], 512⟩) (env (form A ++ mat S ++ vec u)) ak005x1975 ak005x1993 (by decide +kernel))
    (E.equal (⟨[.slot 15, .slot 9, .slot 3], 512⟩) (env (form A ++ mat S ++ vec u)) ak005x2060 ak005x2078 (by decide +kernel)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma contract_dot (S : Mat ℝ) (v : Vec ℝ) :
    ((A.contract S).mulVec u).dot v = -(S.dot (A.pair u v)) := by
  exact (E.equal (⟨[.slot 15, .slot 9, .slot 3, .slot 3], 512⟩) (env (form A ++ mat S ++ vec u ++ vec v)) ak005x2083 ak005x2101 (by decide +kernel))
private lemma M_change :
    (A.changeBasis X g).M u = cong X g (A.M (X.mulVec u)) :=
  pair_change ..
private lemma h_change :
    (A.changeBasis X g).h u = g^3 * X.det^2 * A.h (X.mulVec u) := by
  rw [h, h, M_change, cong, det_scale, det_mul, det_mul, det_transpose]
  ring
private lemma d_change :
    (A.changeBasis X g).d u = dual X g (A.d (X.mulVec u)) := by
  rw [d, M_change, cong_apply, d]
private lemma N_change :
    (A.changeBasis X g).N u = cong X (g^3*X.det^2) (A.N (X.mulVec u)) := by
  refine mat_ext (fun v => vec_ext (fun w => ?_))
  rw [cong_apply, dual_dot, N, N, contract_dot, contract_dot,
    M_change, pair_change, mixed_det, mul_neg]
private lemma g3_eq : A.g3 u = (A.N u).mulVec u :=
  (A.contract_apply u _).symm
private lemma g3_change :
    (A.changeBasis X g).g3 u = dual X (g^3*X.det^2) (A.g3 (X.mulVec u)) := by
  rw [g3_eq, N_change, cong_apply, g3_eq]
private lemma kCol_change :
    X.mulVec ((A.changeBasis X g).kCol u) =
      (A.kCol (X.mulVec u)).scale (g^5 * X.det^4) := by
  rw [kCol, M_change, g3_change, adj_dual, kCol]
  congr 1
  ring
private lemma wCol_change :
    X.mulVec ((A.changeBasis X g).wCol u) =
      (A.wCol (X.mulVec u)).scale (g^4 * X.det^3) := by
  rw [wCol, d_change, g3_change, cross_dual, wCol]
  congr 1
  ring
private lemma extra_change :
    X.mulVec ((A.changeBasis X g).extra u) =
      (A.extra (X.mulVec u)).scale (g^7 * X.det^6) := by
  rw [extra, N_change, d_change, adj_dual, extra]
  congr 1
  ring
private lemma t9_change :
    (A.changeBasis X g).t9 u = g^8 * X.det^6 * A.t9 (X.mulVec u) := by
  have eqn (B : Form ℝ) (v : Vec ℝ) : B.t9 v = (B.g3 v).dot (B.kCol v) := rfl
  rw [eqn, eqn, g3_change, dual_dot, kCol_change, Vec.dot_scale]
  ring
end
section
variable {R S : Type} [CommRing R] [CommRing S] {f : R → S} (H : IsMap f)
  (A : Form R) (u : Vec R)
include H
private lemma d_map :
    (A.d u).map f = (A.map f).d (u.map f) := by
  simp only [d, H.mulVec, H.M]
private lemma contractVec_map (B : Mat R) :
    (A.contractVec B u).map f = (A.map f).contractVec (B.map f) (u.map f) := by
  simp only [contractVec, ← H.partials]
  simp only [Vec.map, H.neg, H.mat_dot]
private lemma N_map :
    (A.N u).map f = (A.map f).N (u.map f) := by
  unfold N contract
  rw [Mat.map]
  simp only [contractVec_map H, map_transpose, H.adj, H.M]
  simp [Vec.e1, Vec.e2, Vec.e3, Vec.map, H.zero, H.one]
private lemma kCol_map :
    (A.kCol u).map f = (A.map f).kCol (u.map f) := by
  simp only [kCol, H.mulVec, H.g3, H.adj, H.M]
private lemma wCol_map :
    (A.wCol u).map f = (A.map f).wCol (u.map f) := by
  simp only [wCol, H.cross, d_map H, H.g3]
private lemma lCol_map :
    (A.lCol u).map f = (A.map f).lCol (u.map f) := by
  simp only [lCol, extra, H.vec_add, H.vec_scale, H.mul, H.neg, H.ofNat, H.one, H.q, H.h,
    H.mulVec, H.adj, N_map H, d_map H]
end
end Form
namespace Phys
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma tensor_q (v : Vec ℝ) : tensor.q v = q v := by
  exact (E.equal (ternary 4 32) (env (vec v)) ak005x2146 ak005x2156 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma tensor_h (v : Vec ℝ) : delta^2 * tensor.h v = h v := by
  exact (E.equal (ternary 6 32) (env (vec v)) ak005x2219 ak005x2235 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma tensor_t (v : Vec ℝ) : delta^6 * tensor.t9 v = 9 * t v := by
  exact (E.equal (ternary 14 64) (env (vec v)) ak005x2320 ak005x2397 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma tensor_k (v : Vec ℝ) :
    (tensor.kCol v).scale (delta^4) = (k v).scale 3 := by
  exact (Vec.ext
    (E.equal (ternary 9 64) (env (vec v)) ak005x2399 ak005x2402 (by decide +kernel))
    (E.equal (ternary 9 64) (env (vec v)) ak005x2403 ak005x2405 (by decide +kernel))
    (E.equal (ternary 9 64) (env (vec v)) ak005x2406 ak005x2408 (by decide +kernel)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma tensor_w (v : Vec ℝ) :
    (tensor.wCol v).scale (delta^3) = (w v).scale 3 := by
  exact (Vec.ext
    (E.equal (ternary 8 64) (env (vec v)) ak005x2423 ak005x2440 (by decide +kernel))
    (E.equal (ternary 8 64) (env (vec v)) ak005x2449 ak005x2459 (by decide +kernel))
    (E.equal (ternary 8 64) (env (vec v)) ak005x2463 ak005x2468 (by decide +kernel)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma tensor_l (v : Vec ℝ) :
    ((tensor.extra v).scale (delta^6)).scale (-1) +
      v.scale (-351 * q v * h v) = (l v).scale 9 := by
  exact (Vec.ext
    (E.equal (ternary 11 64) (env (vec v)) ak005x2616 ak005x2627 (by decide +kernel))
    (E.equal (ternary 11 64) (env (vec v)) ak005x2705 ak005x2715 (by decide +kernel))
    (E.equal (ternary 11 64) (env (vec v)) ak005x2733 ak005x2742 (by decide +kernel)))
theorem eval_model {X : Mat ℝ} {g} {A} (m : Model X g A) (u : Vec ℝ) :
    A.q u = g * q (X.mulVec u) ∧
    A.h u = g^3 * X.vol^2 * h (X.mulVec u) ∧
    A.t9 u = 9 * g^8 * X.vol^6 * t (X.mulVec u) := by
  change tensor.changeBasis X g = A at m
  rw [← m, Form.q_change, Form.h_change, Form.t9_change, tensor_q, ← vol_mul_delta]
  refine ⟨rfl, ?_, ?_⟩
  · rw [← tensor_h]; ring
  · calc
      _ = g^8 * X.vol^6 * (delta^6 * tensor.t9 (X.mulVec u)) := by ring
      _ = _ := by rw [tensor_t]; ring
theorem changeModel {X Y P : Mat ℝ} {r g : ℝ} {A B}
    (nr : r ≠ 0) (rel : X * P = Y.scale r)
    (m : Model X 1 A) (coeffs : (A.pull P).scale g = B.scale (r^4)) :
    Model Y g B := by
  change tensor.changeBasis X 1 = A at m
  change tensor.changeBasis Y g = B
  apply Form.scale_inj (pow_ne_zero 4 nr)
  rw [← coeffs, ← m, Form.pull_change, rel, ← Form.change_scale,
    Form.changeBasis, Form.changeBasis, Form.scale_scale, mul_one]
theorem frameQ {L : Mat ℝ} {A : Form ℤ} {v}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v) :
    InQ L (k v) ∧ InQ L (w v) ∧ InQ L (l v) := by
  obtain ⟨u,rfl⟩ := hv
  have det := det_of_vol vol
  have H := IsMap.intCast ℝ
  change tensor.changeBasis L 1 = A.map Int.cast at m
  refine ⟨⟨3, by decide, A.kCol u, ?_⟩, ⟨3, by decide, A.wCol u, ?_⟩,
    ⟨9, by decide, A.lCol u, ?_⟩⟩ <;> unfold Vec.cast
  · rw [Form.kCol_map H, ← m, Form.kCol_change, det]
    simp [tensor_k]
  · rw [Form.wCol_map H, ← m, Form.wCol_change, det]
    simp [tensor_w]
  · rw [Form.lCol_map H, ← m, Form.lCol, mulVec_add, mulVec_scale, mulVec_scale,
      Form.extra_change, Form.q_change, Form.h_change, det]
    simp only [one_pow, one_mul, tensor_q, tensor_h, tensor_l, Int.cast_ofNat]
end Phys
end OAI.NumberTheory.Beal.Klein
end
end
