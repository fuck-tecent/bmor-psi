import Conjectures.Erdos.P364.Run00
import Conjectures.Erdos.P364.Run01
import Conjectures.Erdos.P364.Run02
import Conjectures.Erdos.P364.Run03
import Conjectures.Erdos.P364.Run04
import Conjectures.Erdos.P364.Run05
import Conjectures.Erdos.P364.Run06
import Conjectures.Erdos.P364.Run07
import Conjectures.Erdos.P364.Run08
import Conjectures.Erdos.P364.Run09
import Conjectures.Erdos.P364.Run10
import Conjectures.Erdos.P364.Run11
import Conjectures.Erdos.P364.Run12
import Conjectures.Erdos.P364.Run13
import Conjectures.Erdos.P364.Run14
import Conjectures.Erdos.P364.Run15
import Conjectures.Erdos.P364.Run16
import Conjectures.Erdos.P364.Run17
import Conjectures.Erdos.P364.Run18
import Conjectures.Erdos.P364.Run19
import Conjectures.Erdos.P364.Run20
import Conjectures.Erdos.P364.Run21
import Conjectures.Erdos.P364.Run22
import Conjectures.Erdos.P364.Run23
import Conjectures.Erdos.P364.Run24
import Conjectures.Erdos.P364.Run25
import Conjectures.Erdos.P364.Run26
import Conjectures.Erdos.P364.Run27
import Conjectures.Erdos.P364.Run28
import Conjectures.Erdos.P364.Run29
import Conjectures.Erdos.P364.Run30
import Conjectures.Erdos.P364.Run31
import Conjectures.Erdos.P364.Run32
import Conjectures.Erdos.P364.Run33
import Conjectures.Erdos.P364.Run34
import Conjectures.Erdos.P364.Run35
import Conjectures.Erdos.P364.Run36
import Conjectures.Erdos.P364.Run37
import Conjectures.Erdos.P364.Run38
import Conjectures.Erdos.P364.Run39
import Conjectures.Erdos.P364.Run40
import Conjectures.Erdos.P364.Run41
import Conjectures.Erdos.P364.Run42
import Conjectures.Erdos.P364.Run43
import Conjectures.Erdos.P364.Run44
import Conjectures.Erdos.P364.Run45
import Conjectures.Erdos.P364.Run46
import Conjectures.Erdos.P364.Run47
import Conjectures.Erdos.P364.Run48
import Conjectures.Erdos.P364.Run49
import Conjectures.Erdos.P364.Run50
import Conjectures.Erdos.P364.Run51
import Conjectures.Erdos.P364.Run52
import Conjectures.Erdos.P364.Run53
import Conjectures.Erdos.P364.Run54
import Conjectures.Erdos.P364.Run55
import Conjectures.Erdos.P364.Run56
import Conjectures.Erdos.P364.Run57
import Conjectures.Erdos.P364.Run58
import Conjectures.Erdos.P364.Run59

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, check the EMW lattice enumeration by kernel reduction.
-/

namespace BealWork.Packed

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14638 : Column true 3 0 5 6 :=
  Column.one (Ticket.close (t := ⟨true,3,0,5⟩) (by decide +kernel) s14629 s14630 s14631 s14632 s14633 s14634 s14635 s14636 s14637)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14649 : Column true 3 0 7 8 :=
  Column.one (Ticket.close (t := ⟨true,3,0,7⟩) (by decide +kernel) s14640 s14641 s14642 s14643 s14644 s14645 s14646 s14647 s14648)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14660 : Column true 3 0 10 11 :=
  Column.one (Ticket.close (t := ⟨true,3,0,10⟩) (by decide +kernel) s14651 s14652 s14653 s14654 s14655 s14656 s14657 s14658 s14659)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14670 : Column true 3 0 11 12 :=
  Column.one (Ticket.close (t := ⟨true,3,0,11⟩) (by decide +kernel) s14661 s14662 s14663 s14664 s14665 s14666 s14667 s14668 s14669)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14681 : Column true 3 0 13 14 :=
  Column.one (Ticket.close (t := ⟨true,3,0,13⟩) (by decide +kernel) s14672 s14673 s14674 s14675 s14676 s14677 s14678 s14679 s14680)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14691 : Column true 3 0 14 15 :=
  Column.one (Ticket.close (t := ⟨true,3,0,14⟩) (by decide +kernel) s14682 s14683 s14684 s14685 s14686 s14687 s14688 s14689 s14690)

theorem row1_3_0 : Row true 3 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s14628 (Column.join s14638 s14639)) (Column.join s14649 (Column.join s14650 s14660))) (Column.join (Column.join s14670 (Column.join s14671 s14681)) (Column.join (Column.join s14691 s14692) (Column.join s14693 s14694)))) (Column.join (Column.join (Column.join s14695 (Column.join s14696 s14697)) (Column.join s14698 (Column.join s14699 s14700))) (Column.join (Column.join s14701 (Column.join s14702 s14703)) (Column.join (Column.join s14704 s14705) (Column.join s14706 s14707))))) (Column.join (Column.join (Column.join (Column.join s14708 (Column.join s14709 s14710)) (Column.join s14711 (Column.join s14712 s14713))) (Column.join (Column.join s14714 (Column.join s14715 s14716)) (Column.join (Column.join s14717 s14718) (Column.join s14719 s14720)))) (Column.join (Column.join (Column.join s14721 (Column.join s14722 s14723)) (Column.join s14724 (Column.join s14725 s14726))) (Column.join (Column.join s14727 (Column.join s14728 s14729)) (Column.join (Column.join s14730 s14731) (Column.join s14732 s14733))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14792 : Column true 3 1 4 5 :=
  Column.one (Ticket.close (t := ⟨true,3,1,4⟩) (by decide +kernel) s14735 s14744 s14753 s14762 s14763 s14764 s14765 s14774 s14783)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14874 : Column true 3 1 5 6 :=
  Column.one (Ticket.close (t := ⟨true,3,1,5⟩) (by decide +kernel) s14793 s14802 s14811 s14820 s14829 s14838 s14847 s14856 s14865)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14944 : Column true 3 1 6 7 :=
  Column.one (Ticket.close (t := ⟨true,3,1,6⟩) (by decide +kernel) s14875 s14884 s14893 s14902 s14907 s14912 s14917 s14926 s14935)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14979 : Column true 3 1 8 9 :=
  Column.one (Ticket.close (t := ⟨true,3,1,8⟩) (by decide +kernel) s14946 s14951 s14956 s14961 s14962 s14963 s14964 s14969 s14974)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15013 : Column true 3 1 9 10 :=
  Column.one (Ticket.close (t := ⟨true,3,1,9⟩) (by decide +kernel) s14980 s14985 s14990 s14995 s14996 s14997 s14998 s15003 s15008)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15047 : Column true 3 1 10 11 :=
  Column.one (Ticket.close (t := ⟨true,3,1,10⟩) (by decide +kernel) s15014 s15019 s15024 s15029 s15030 s15031 s15032 s15037 s15042)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15058 : Column true 3 1 12 13 :=
  Column.one (Ticket.close (t := ⟨true,3,1,12⟩) (by decide +kernel) s15049 s15050 s15051 s15052 s15053 s15054 s15055 s15056 s15057)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15068 : Column true 3 1 13 14 :=
  Column.one (Ticket.close (t := ⟨true,3,1,13⟩) (by decide +kernel) s15059 s15060 s15061 s15062 s15063 s15064 s15065 s15066 s15067)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15078 : Column true 3 1 14 15 :=
  Column.one (Ticket.close (t := ⟨true,3,1,14⟩) (by decide +kernel) s15069 s15070 s15071 s15072 s15073 s15074 s15075 s15076 s15077)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15089 : Column true 3 1 16 17 :=
  Column.one (Ticket.close (t := ⟨true,3,1,16⟩) (by decide +kernel) s15080 s15081 s15082 s15083 s15084 s15085 s15086 s15087 s15088)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15100 : Column true 3 1 18 19 :=
  Column.one (Ticket.close (t := ⟨true,3,1,18⟩) (by decide +kernel) s15091 s15092 s15093 s15094 s15095 s15096 s15097 s15098 s15099)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15111 : Column true 3 1 20 21 :=
  Column.one (Ticket.close (t := ⟨true,3,1,20⟩) (by decide +kernel) s15102 s15103 s15104 s15105 s15106 s15107 s15108 s15109 s15110)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15121 : Column true 3 1 21 22 :=
  Column.one (Ticket.close (t := ⟨true,3,1,21⟩) (by decide +kernel) s15112 s15113 s15114 s15115 s15116 s15117 s15118 s15119 s15120)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15131 : Column true 3 1 22 23 :=
  Column.one (Ticket.close (t := ⟨true,3,1,22⟩) (by decide +kernel) s15122 s15123 s15124 s15125 s15126 s15127 s15128 s15129 s15130)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15142 : Column true 3 1 24 25 :=
  Column.one (Ticket.close (t := ⟨true,3,1,24⟩) (by decide +kernel) s15133 s15134 s15135 s15136 s15137 s15138 s15139 s15140 s15141)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15152 : Column true 3 1 25 26 :=
  Column.one (Ticket.close (t := ⟨true,3,1,25⟩) (by decide +kernel) s15143 s15144 s15145 s15146 s15147 s15148 s15149 s15150 s15151)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15162 : Column true 3 1 26 27 :=
  Column.one (Ticket.close (t := ⟨true,3,1,26⟩) (by decide +kernel) s15153 s15154 s15155 s15156 s15157 s15158 s15159 s15160 s15161)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15173 : Column true 3 1 28 29 :=
  Column.one (Ticket.close (t := ⟨true,3,1,28⟩) (by decide +kernel) s15164 s15165 s15166 s15167 s15168 s15169 s15170 s15171 s15172)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15183 : Column true 3 1 29 30 :=
  Column.one (Ticket.close (t := ⟨true,3,1,29⟩) (by decide +kernel) s15174 s15175 s15176 s15177 s15178 s15179 s15180 s15181 s15182)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15193 : Column true 3 1 30 31 :=
  Column.one (Ticket.close (t := ⟨true,3,1,30⟩) (by decide +kernel) s15184 s15185 s15186 s15187 s15188 s15189 s15190 s15191 s15192)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15204 : Column true 3 1 32 33 :=
  Column.one (Ticket.close (t := ⟨true,3,1,32⟩) (by decide +kernel) s15195 s15196 s15197 s15198 s15199 s15200 s15201 s15202 s15203)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15215 : Column true 3 1 34 35 :=
  Column.one (Ticket.close (t := ⟨true,3,1,34⟩) (by decide +kernel) s15206 s15207 s15208 s15209 s15210 s15211 s15212 s15213 s15214)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15226 : Column true 3 1 36 37 :=
  Column.one (Ticket.close (t := ⟨true,3,1,36⟩) (by decide +kernel) s15217 s15218 s15219 s15220 s15221 s15222 s15223 s15224 s15225)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15236 : Column true 3 1 37 38 :=
  Column.one (Ticket.close (t := ⟨true,3,1,37⟩) (by decide +kernel) s15227 s15228 s15229 s15230 s15231 s15232 s15233 s15234 s15235)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15246 : Column true 3 1 38 39 :=
  Column.one (Ticket.close (t := ⟨true,3,1,38⟩) (by decide +kernel) s15237 s15238 s15239 s15240 s15241 s15242 s15243 s15244 s15245)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15257 : Column true 3 1 40 41 :=
  Column.one (Ticket.close (t := ⟨true,3,1,40⟩) (by decide +kernel) s15248 s15249 s15250 s15251 s15252 s15253 s15254 s15255 s15256)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15267 : Column true 3 1 41 42 :=
  Column.one (Ticket.close (t := ⟨true,3,1,41⟩) (by decide +kernel) s15258 s15259 s15260 s15261 s15262 s15263 s15264 s15265 s15266)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15278 : Column true 3 1 44 45 :=
  Column.one (Ticket.close (t := ⟨true,3,1,44⟩) (by decide +kernel) s15269 s15270 s15271 s15272 s15273 s15274 s15275 s15276 s15277)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15288 : Column true 3 1 45 46 :=
  Column.one (Ticket.close (t := ⟨true,3,1,45⟩) (by decide +kernel) s15279 s15280 s15281 s15282 s15283 s15284 s15285 s15286 s15287)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15298 : Column true 3 1 46 47 :=
  Column.one (Ticket.close (t := ⟨true,3,1,46⟩) (by decide +kernel) s15289 s15290 s15291 s15292 s15293 s15294 s15295 s15296 s15297)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15309 : Column true 3 1 48 49 :=
  Column.one (Ticket.close (t := ⟨true,3,1,48⟩) (by decide +kernel) s15300 s15301 s15302 s15303 s15304 s15305 s15306 s15307 s15308)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15319 : Column true 3 1 49 50 :=
  Column.one (Ticket.close (t := ⟨true,3,1,49⟩) (by decide +kernel) s15310 s15311 s15312 s15313 s15314 s15315 s15316 s15317 s15318)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15329 : Column true 3 1 50 51 :=
  Column.one (Ticket.close (t := ⟨true,3,1,50⟩) (by decide +kernel) s15320 s15321 s15322 s15323 s15324 s15325 s15326 s15327 s15328)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15340 : Column true 3 1 52 53 :=
  Column.one (Ticket.close (t := ⟨true,3,1,52⟩) (by decide +kernel) s15331 s15332 s15333 s15334 s15335 s15336 s15337 s15338 s15339)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15350 : Column true 3 1 53 54 :=
  Column.one (Ticket.close (t := ⟨true,3,1,53⟩) (by decide +kernel) s15341 s15342 s15343 s15344 s15345 s15346 s15347 s15348 s15349)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15362 : Column true 3 1 57 58 :=
  Column.one (Ticket.close (t := ⟨true,3,1,57⟩) (by decide +kernel) s15353 s15354 s15355 s15356 s15357 s15358 s15359 s15360 s15361)

theorem row1_3_1 : Row true 3 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s14734 s14792) (Column.join s14874 (Column.join s14944 s14945))) (Column.join (Column.join s14979 (Column.join s15013 s15047)) (Column.join s15048 (Column.join s15058 s15068)))) (Column.join (Column.join (Column.join s15078 (Column.join s15079 s15089)) (Column.join s15090 (Column.join s15100 s15101))) (Column.join (Column.join s15111 (Column.join s15121 s15131)) (Column.join s15132 (Column.join s15142 s15152))))) (Column.join (Column.join (Column.join (Column.join s15162 s15163) (Column.join s15173 (Column.join s15183 s15193))) (Column.join (Column.join s15194 (Column.join s15204 s15205)) (Column.join s15215 (Column.join s15216 s15226)))) (Column.join (Column.join (Column.join s15236 (Column.join s15246 s15247)) (Column.join s15257 (Column.join s15267 s15268))) (Column.join (Column.join s15278 (Column.join s15288 s15298)) (Column.join s15299 (Column.join s15309 s15319)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s15329 s15330) (Column.join s15340 (Column.join s15350 s15351))) (Column.join (Column.join s15352 (Column.join s15362 s15363)) (Column.join s15364 (Column.join s15365 s15366)))) (Column.join (Column.join (Column.join s15367 (Column.join s15368 s15369)) (Column.join s15370 (Column.join s15371 s15372))) (Column.join (Column.join s15373 (Column.join s15374 s15375)) (Column.join s15376 (Column.join s15377 s15378))))) (Column.join (Column.join (Column.join (Column.join s15379 (Column.join s15380 s15381)) (Column.join s15382 (Column.join s15383 s15384))) (Column.join (Column.join s15385 (Column.join s15386 s15387)) (Column.join s15388 (Column.join s15389 s15390)))) (Column.join (Column.join (Column.join s15391 (Column.join s15392 s15393)) (Column.join s15394 (Column.join s15395 s15396))) (Column.join (Column.join s15397 (Column.join s15398 s15399)) (Column.join s15400 (Column.join s15401 s15402))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s15403 s15404) (Column.join s15405 (Column.join s15406 s15407))) (Column.join (Column.join s15408 (Column.join s15409 s15410)) (Column.join s15411 (Column.join s15412 s15413)))) (Column.join (Column.join (Column.join s15414 (Column.join s15415 s15416)) (Column.join s15417 (Column.join s15418 s15419))) (Column.join (Column.join s15420 (Column.join s15421 s15422)) (Column.join s15423 (Column.join s15424 s15425))))) (Column.join (Column.join (Column.join (Column.join s15426 (Column.join s15427 s15428)) (Column.join s15429 (Column.join s15430 s15431))) (Column.join (Column.join s15432 (Column.join s15433 s15434)) (Column.join s15435 (Column.join s15436 s15437)))) (Column.join (Column.join (Column.join s15438 (Column.join s15439 s15440)) (Column.join s15441 (Column.join s15442 s15443))) (Column.join (Column.join s15444 (Column.join s15445 s15446)) (Column.join s15447 (Column.join s15448 s15449)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s15450 s15451) (Column.join s15452 (Column.join s15453 s15454))) (Column.join (Column.join s15455 (Column.join s15456 s15457)) (Column.join s15458 (Column.join s15459 s15460)))) (Column.join (Column.join (Column.join s15461 (Column.join s15462 s15463)) (Column.join s15464 (Column.join s15465 s15466))) (Column.join (Column.join s15467 (Column.join s15468 s15469)) (Column.join s15470 (Column.join s15471 s15472))))) (Column.join (Column.join (Column.join (Column.join s15473 (Column.join s15474 s15475)) (Column.join s15476 (Column.join s15477 s15478))) (Column.join (Column.join s15479 (Column.join s15480 s15481)) (Column.join s15482 (Column.join s15483 s15484)))) (Column.join (Column.join (Column.join s15485 (Column.join s15486 s15487)) (Column.join s15488 (Column.join s15489 s15490))) (Column.join (Column.join s15491 (Column.join s15492 s15493)) (Column.join s15494 (Column.join s15495 s15496))))))))

theorem vert1_3 : Vertical true 3 4 :=
  Vertical.one (Horizontal.join (Horizontal.one row1_3_0) (Horizontal.one row1_3_1))

theorem row1_4_0 : Row true 4 0 :=
  s15497

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15556 : Column true 4 1 5 6 :=
  Column.one (Ticket.close (t := ⟨true,4,1,5⟩) (by decide +kernel) s15499 s15508 s15517 s15526 s15527 s15528 s15529 s15538 s15547)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15567 : Column true 4 1 9 10 :=
  Column.one (Ticket.close (t := ⟨true,4,1,9⟩) (by decide +kernel) s15558 s15559 s15560 s15561 s15562 s15563 s15564 s15565 s15566)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15578 : Column true 4 1 11 12 :=
  Column.one (Ticket.close (t := ⟨true,4,1,11⟩) (by decide +kernel) s15569 s15570 s15571 s15572 s15573 s15574 s15575 s15576 s15577)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15589 : Column true 4 1 15 16 :=
  Column.one (Ticket.close (t := ⟨true,4,1,15⟩) (by decide +kernel) s15580 s15581 s15582 s15583 s15584 s15585 s15586 s15587 s15588)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15600 : Column true 4 1 17 18 :=
  Column.one (Ticket.close (t := ⟨true,4,1,17⟩) (by decide +kernel) s15591 s15592 s15593 s15594 s15595 s15596 s15597 s15598 s15599)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15611 : Column true 4 1 21 22 :=
  Column.one (Ticket.close (t := ⟨true,4,1,21⟩) (by decide +kernel) s15602 s15603 s15604 s15605 s15606 s15607 s15608 s15609 s15610)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15622 : Column true 4 1 23 24 :=
  Column.one (Ticket.close (t := ⟨true,4,1,23⟩) (by decide +kernel) s15613 s15614 s15615 s15616 s15617 s15618 s15619 s15620 s15621)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15633 : Column true 4 1 27 28 :=
  Column.one (Ticket.close (t := ⟨true,4,1,27⟩) (by decide +kernel) s15624 s15625 s15626 s15627 s15628 s15629 s15630 s15631 s15632)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15644 : Column true 4 1 29 30 :=
  Column.one (Ticket.close (t := ⟨true,4,1,29⟩) (by decide +kernel) s15635 s15636 s15637 s15638 s15639 s15640 s15641 s15642 s15643)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15655 : Column true 4 1 33 34 :=
  Column.one (Ticket.close (t := ⟨true,4,1,33⟩) (by decide +kernel) s15646 s15647 s15648 s15649 s15650 s15651 s15652 s15653 s15654)

theorem row1_4_1 : Row true 4 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s15498 (Column.join s15556 s15557)) (Column.join (Column.join s15567 s15568) (Column.join s15578 s15579))) (Column.join (Column.join (Column.join s15589 s15590) (Column.join s15600 s15601)) (Column.join (Column.join s15611 s15612) (Column.join s15622 s15623)))) (Column.join (Column.join (Column.join (Column.join s15633 s15634) (Column.join s15644 s15645)) (Column.join (Column.join s15655 s15656) (Column.join s15657 s15658))) (Column.join (Column.join (Column.join s15659 s15660) (Column.join s15661 s15662)) (Column.join (Column.join s15663 s15664) (Column.join s15665 s15666))))) (Column.join (Column.join (Column.join (Column.join s15667 (Column.join s15668 s15669)) (Column.join (Column.join s15670 s15671) (Column.join s15672 s15673))) (Column.join (Column.join (Column.join s15674 s15675) (Column.join s15676 s15677)) (Column.join (Column.join s15678 s15679) (Column.join s15680 s15681)))) (Column.join (Column.join (Column.join (Column.join s15682 s15683) (Column.join s15684 s15685)) (Column.join (Column.join s15686 s15687) (Column.join s15688 s15689))) (Column.join (Column.join (Column.join s15690 s15691) (Column.join s15692 s15693)) (Column.join (Column.join s15694 s15695) (Column.join s15696 s15697))))))

theorem row1_4_2 : Row true 4 2 :=
  s15698

theorem vert1_4 : Vertical true 4 5 :=
  Vertical.one (Horizontal.join (Horizontal.one row1_4_0) (Horizontal.join (Horizontal.one row1_4_1) (Horizontal.one row1_4_2)))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15709 : Column true 5 0 6 7 :=
  Column.one (Ticket.close (t := ⟨true,5,0,6⟩) (by decide +kernel) s15700 s15701 s15702 s15703 s15704 s15705 s15706 s15707 s15708)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15719 : Column true 5 0 7 8 :=
  Column.one (Ticket.close (t := ⟨true,5,0,7⟩) (by decide +kernel) s15710 s15711 s15712 s15713 s15714 s15715 s15716 s15717 s15718)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15730 : Column true 5 0 11 12 :=
  Column.one (Ticket.close (t := ⟨true,5,0,11⟩) (by decide +kernel) s15721 s15722 s15723 s15724 s15725 s15726 s15727 s15728 s15729)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15741 : Column true 5 0 13 14 :=
  Column.one (Ticket.close (t := ⟨true,5,0,13⟩) (by decide +kernel) s15732 s15733 s15734 s15735 s15736 s15737 s15738 s15739 s15740)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15751 : Column true 5 0 14 15 :=
  Column.one (Ticket.close (t := ⟨true,5,0,14⟩) (by decide +kernel) s15742 s15743 s15744 s15745 s15746 s15747 s15748 s15749 s15750)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15762 : Column true 5 0 17 18 :=
  Column.one (Ticket.close (t := ⟨true,5,0,17⟩) (by decide +kernel) s15753 s15754 s15755 s15756 s15757 s15758 s15759 s15760 s15761)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15773 : Column true 5 0 19 20 :=
  Column.one (Ticket.close (t := ⟨true,5,0,19⟩) (by decide +kernel) s15764 s15765 s15766 s15767 s15768 s15769 s15770 s15771 s15772)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15784 : Column true 5 0 22 23 :=
  Column.one (Ticket.close (t := ⟨true,5,0,22⟩) (by decide +kernel) s15775 s15776 s15777 s15778 s15779 s15780 s15781 s15782 s15783)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15794 : Column true 5 0 23 24 :=
  Column.one (Ticket.close (t := ⟨true,5,0,23⟩) (by decide +kernel) s15785 s15786 s15787 s15788 s15789 s15790 s15791 s15792 s15793)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15805 : Column true 5 0 26 27 :=
  Column.one (Ticket.close (t := ⟨true,5,0,26⟩) (by decide +kernel) s15796 s15797 s15798 s15799 s15800 s15801 s15802 s15803 s15804)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15816 : Column true 5 0 29 30 :=
  Column.one (Ticket.close (t := ⟨true,5,0,29⟩) (by decide +kernel) s15807 s15808 s15809 s15810 s15811 s15812 s15813 s15814 s15815)

theorem row1_5_0 : Row true 5 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s15699 s15709) (Column.join s15719 s15720)) (Column.join (Column.join s15730 s15731) (Column.join s15741 s15751))) (Column.join (Column.join (Column.join s15752 s15762) (Column.join s15763 s15773)) (Column.join (Column.join s15774 s15784) (Column.join s15794 s15795)))) (Column.join (Column.join (Column.join (Column.join s15805 s15806) (Column.join s15816 s15817)) (Column.join (Column.join s15818 s15819) (Column.join s15820 s15821))) (Column.join (Column.join (Column.join s15822 s15823) (Column.join s15824 s15825)) (Column.join (Column.join s15826 s15827) (Column.join s15828 (Column.join s15829 s15830)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s15831 s15832) (Column.join s15833 s15834)) (Column.join (Column.join s15835 s15836) (Column.join s15837 s15838))) (Column.join (Column.join (Column.join s15839 s15840) (Column.join s15841 s15842)) (Column.join (Column.join s15843 s15844) (Column.join s15845 s15846)))) (Column.join (Column.join (Column.join (Column.join s15847 s15848) (Column.join s15849 s15850)) (Column.join (Column.join s15851 s15852) (Column.join s15853 s15854))) (Column.join (Column.join (Column.join s15855 s15856) (Column.join s15857 s15858)) (Column.join (Column.join s15859 s15860) (Column.join s15861 (Column.join s15862 s15863)))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15898 : Column true 5 1 6 7 :=
  Column.one (Ticket.close (t := ⟨true,5,1,6⟩) (by decide +kernel) s15865 s15870 s15875 s15880 s15881 s15882 s15883 s15888 s15893)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15920 : Column true 5 1 7 8 :=
  Column.one (Ticket.close (t := ⟨true,5,1,7⟩) (by decide +kernel) s15899 s15900 s15901 s15902 s15903 s15904 s15905 s15910 s15915)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15930 : Column true 5 1 8 9 :=
  Column.one (Ticket.close (t := ⟨true,5,1,8⟩) (by decide +kernel) s15921 s15922 s15923 s15924 s15925 s15926 s15927 s15928 s15929)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15941 : Column true 5 1 12 13 :=
  Column.one (Ticket.close (t := ⟨true,5,1,12⟩) (by decide +kernel) s15932 s15933 s15934 s15935 s15936 s15937 s15938 s15939 s15940)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15952 : Column true 5 1 15 16 :=
  Column.one (Ticket.close (t := ⟨true,5,1,15⟩) (by decide +kernel) s15943 s15944 s15945 s15946 s15947 s15948 s15949 s15950 s15951)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15962 : Column true 5 1 16 17 :=
  Column.one (Ticket.close (t := ⟨true,5,1,16⟩) (by decide +kernel) s15953 s15954 s15955 s15956 s15957 s15958 s15959 s15960 s15961)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15973 : Column true 5 1 18 19 :=
  Column.one (Ticket.close (t := ⟨true,5,1,18⟩) (by decide +kernel) s15964 s15965 s15966 s15967 s15968 s15969 s15970 s15971 s15972)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15983 : Column true 5 1 19 20 :=
  Column.one (Ticket.close (t := ⟨true,5,1,19⟩) (by decide +kernel) s15974 s15975 s15976 s15977 s15978 s15979 s15980 s15981 s15982)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s15994 : Column true 5 1 22 23 :=
  Column.one (Ticket.close (t := ⟨true,5,1,22⟩) (by decide +kernel) s15985 s15986 s15987 s15988 s15989 s15990 s15991 s15992 s15993)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16005 : Column true 5 1 24 25 :=
  Column.one (Ticket.close (t := ⟨true,5,1,24⟩) (by decide +kernel) s15996 s15997 s15998 s15999 s16000 s16001 s16002 s16003 s16004)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16016 : Column true 5 1 27 28 :=
  Column.one (Ticket.close (t := ⟨true,5,1,27⟩) (by decide +kernel) s16007 s16008 s16009 s16010 s16011 s16012 s16013 s16014 s16015)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16026 : Column true 5 1 28 29 :=
  Column.one (Ticket.close (t := ⟨true,5,1,28⟩) (by decide +kernel) s16017 s16018 s16019 s16020 s16021 s16022 s16023 s16024 s16025)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16037 : Column true 5 1 30 31 :=
  Column.one (Ticket.close (t := ⟨true,5,1,30⟩) (by decide +kernel) s16028 s16029 s16030 s16031 s16032 s16033 s16034 s16035 s16036)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16047 : Column true 5 1 31 32 :=
  Column.one (Ticket.close (t := ⟨true,5,1,31⟩) (by decide +kernel) s16038 s16039 s16040 s16041 s16042 s16043 s16044 s16045 s16046)

theorem row1_5_1 : Row true 5 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s15864 s15898) (Column.join s15920 (Column.join s15930 s15931))) (Column.join (Column.join s15941 s15942) (Column.join s15952 (Column.join s15962 s15963)))) (Column.join (Column.join (Column.join s15973 s15983) (Column.join s15984 (Column.join s15994 s15995))) (Column.join (Column.join s16005 s16006) (Column.join s16016 (Column.join s16026 s16027))))) (Column.join (Column.join (Column.join (Column.join s16037 s16047) (Column.join s16048 (Column.join s16049 s16050))) (Column.join (Column.join s16051 s16052) (Column.join s16053 (Column.join s16054 s16055)))) (Column.join (Column.join (Column.join s16056 s16057) (Column.join s16058 (Column.join s16059 s16060))) (Column.join (Column.join s16061 s16062) (Column.join s16063 (Column.join s16064 s16065)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s16066 s16067) (Column.join s16068 (Column.join s16069 s16070))) (Column.join (Column.join s16071 s16072) (Column.join s16073 (Column.join s16074 s16075)))) (Column.join (Column.join (Column.join s16076 s16077) (Column.join s16078 (Column.join s16079 s16080))) (Column.join (Column.join s16081 s16082) (Column.join s16083 (Column.join s16084 s16085))))) (Column.join (Column.join (Column.join (Column.join s16086 s16087) (Column.join s16088 (Column.join s16089 s16090))) (Column.join (Column.join s16091 s16092) (Column.join s16093 (Column.join s16094 s16095)))) (Column.join (Column.join (Column.join s16096 s16097) (Column.join s16098 (Column.join s16099 s16100))) (Column.join (Column.join s16101 (Column.join s16102 s16103)) (Column.join s16104 (Column.join s16105 s16106)))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16116 : Column true 5 2 5 6 :=
  Column.one (Ticket.close (t := ⟨true,5,2,5⟩) (by decide +kernel) s16107 s16108 s16109 s16110 s16111 s16112 s16113 s16114 s16115)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16150 : Column true 5 2 6 7 :=
  Column.one (Ticket.close (t := ⟨true,5,2,6⟩) (by decide +kernel) s16117 s16122 s16127 s16132 s16133 s16134 s16135 s16140 s16145)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16172 : Column true 5 2 7 8 :=
  Column.one (Ticket.close (t := ⟨true,5,2,7⟩) (by decide +kernel) s16151 s16152 s16153 s16154 s16155 s16156 s16157 s16162 s16167)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16183 : Column true 5 2 9 10 :=
  Column.one (Ticket.close (t := ⟨true,5,2,9⟩) (by decide +kernel) s16174 s16175 s16176 s16177 s16178 s16179 s16180 s16181 s16182)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16193 : Column true 5 2 10 11 :=
  Column.one (Ticket.close (t := ⟨true,5,2,10⟩) (by decide +kernel) s16184 s16185 s16186 s16187 s16188 s16189 s16190 s16191 s16192)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16204 : Column true 5 2 13 14 :=
  Column.one (Ticket.close (t := ⟨true,5,2,13⟩) (by decide +kernel) s16195 s16196 s16197 s16198 s16199 s16200 s16201 s16202 s16203)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16215 : Column true 5 2 15 16 :=
  Column.one (Ticket.close (t := ⟨true,5,2,15⟩) (by decide +kernel) s16206 s16207 s16208 s16209 s16210 s16211 s16212 s16213 s16214)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16226 : Column true 5 2 18 19 :=
  Column.one (Ticket.close (t := ⟨true,5,2,18⟩) (by decide +kernel) s16217 s16218 s16219 s16220 s16221 s16222 s16223 s16224 s16225)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16236 : Column true 5 2 19 20 :=
  Column.one (Ticket.close (t := ⟨true,5,2,19⟩) (by decide +kernel) s16227 s16228 s16229 s16230 s16231 s16232 s16233 s16234 s16235)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16247 : Column true 5 2 21 22 :=
  Column.one (Ticket.close (t := ⟨true,5,2,21⟩) (by decide +kernel) s16238 s16239 s16240 s16241 s16242 s16243 s16244 s16245 s16246)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16257 : Column true 5 2 22 23 :=
  Column.one (Ticket.close (t := ⟨true,5,2,22⟩) (by decide +kernel) s16248 s16249 s16250 s16251 s16252 s16253 s16254 s16255 s16256)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16268 : Column true 5 2 27 28 :=
  Column.one (Ticket.close (t := ⟨true,5,2,27⟩) (by decide +kernel) s16259 s16260 s16261 s16262 s16263 s16264 s16265 s16266 s16267)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16279 : Column true 5 2 30 31 :=
  Column.one (Ticket.close (t := ⟨true,5,2,30⟩) (by decide +kernel) s16270 s16271 s16272 s16273 s16274 s16275 s16276 s16277 s16278)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16289 : Column true 5 2 31 32 :=
  Column.one (Ticket.close (t := ⟨true,5,2,31⟩) (by decide +kernel) s16280 s16281 s16282 s16283 s16284 s16285 s16286 s16287 s16288)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16300 : Column true 5 2 34 35 :=
  Column.one (Ticket.close (t := ⟨true,5,2,34⟩) (by decide +kernel) s16291 s16292 s16293 s16294 s16295 s16296 s16297 s16298 s16299)

theorem row1_5_2 : Row true 5 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s16116 s16150) (Column.join s16172 (Column.join s16173 s16183))) (Column.join (Column.join s16193 s16194) (Column.join s16204 (Column.join s16205 s16215)))) (Column.join (Column.join (Column.join s16216 s16226) (Column.join s16236 (Column.join s16237 s16247))) (Column.join (Column.join s16257 s16258) (Column.join s16268 (Column.join s16269 s16279))))) (Column.join (Column.join (Column.join (Column.join s16289 s16290) (Column.join s16300 (Column.join s16301 s16302))) (Column.join (Column.join s16303 s16304) (Column.join s16305 (Column.join s16306 s16307)))) (Column.join (Column.join (Column.join s16308 s16309) (Column.join s16310 (Column.join s16311 s16312))) (Column.join (Column.join s16313 (Column.join s16314 s16315)) (Column.join s16316 (Column.join s16317 s16318)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s16319 s16320) (Column.join s16321 (Column.join s16322 s16323))) (Column.join (Column.join s16324 s16325) (Column.join s16326 (Column.join s16327 s16328)))) (Column.join (Column.join (Column.join s16329 s16330) (Column.join s16331 (Column.join s16332 s16333))) (Column.join (Column.join s16334 (Column.join s16335 s16336)) (Column.join s16337 (Column.join s16338 s16339))))) (Column.join (Column.join (Column.join (Column.join s16340 s16341) (Column.join s16342 (Column.join s16343 s16344))) (Column.join (Column.join s16345 s16346) (Column.join s16347 (Column.join s16348 s16349)))) (Column.join (Column.join (Column.join s16350 s16351) (Column.join s16352 (Column.join s16353 s16354))) (Column.join (Column.join s16355 (Column.join s16356 s16357)) (Column.join s16358 (Column.join s16359 s16360)))))))

theorem vert1_5 : Vertical true 5 6 :=
  Vertical.one (Horizontal.join (Horizontal.one row1_5_0) (Horizontal.join (Horizontal.one row1_5_1) (Horizontal.one row1_5_2)))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16371 : Column true 6 0 7 8 :=
  Column.one (Ticket.close (t := ⟨true,6,0,7⟩) (by decide +kernel) s16362 s16363 s16364 s16365 s16366 s16367 s16368 s16369 s16370)

theorem row1_6_0 : Row true 6 0 :=
  (Column.join (Column.join (Column.join (Column.join s16361 s16371) (Column.join s16372 s16373)) (Column.join (Column.join s16374 s16375) (Column.join s16376 s16377))) (Column.join (Column.join (Column.join s16378 s16379) (Column.join s16380 s16381)) (Column.join (Column.join s16382 s16383) (Column.join s16384 (Column.join s16385 s16386)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16397 : Column true 6 1 7 8 :=
  Column.one (Ticket.close (t := ⟨true,6,1,7⟩) (by decide +kernel) s16388 s16389 s16390 s16391 s16392 s16393 s16394 s16395 s16396)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16408 : Column true 6 1 9 10 :=
  Column.one (Ticket.close (t := ⟨true,6,1,9⟩) (by decide +kernel) s16399 s16400 s16401 s16402 s16403 s16404 s16405 s16406 s16407)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16419 : Column true 6 1 11 12 :=
  Column.one (Ticket.close (t := ⟨true,6,1,11⟩) (by decide +kernel) s16410 s16411 s16412 s16413 s16414 s16415 s16416 s16417 s16418)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16430 : Column true 6 1 13 14 :=
  Column.one (Ticket.close (t := ⟨true,6,1,13⟩) (by decide +kernel) s16421 s16422 s16423 s16424 s16425 s16426 s16427 s16428 s16429)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16441 : Column true 6 1 15 16 :=
  Column.one (Ticket.close (t := ⟨true,6,1,15⟩) (by decide +kernel) s16432 s16433 s16434 s16435 s16436 s16437 s16438 s16439 s16440)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16452 : Column true 6 1 17 18 :=
  Column.one (Ticket.close (t := ⟨true,6,1,17⟩) (by decide +kernel) s16443 s16444 s16445 s16446 s16447 s16448 s16449 s16450 s16451)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16463 : Column true 6 1 19 20 :=
  Column.one (Ticket.close (t := ⟨true,6,1,19⟩) (by decide +kernel) s16454 s16455 s16456 s16457 s16458 s16459 s16460 s16461 s16462)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16474 : Column true 6 1 23 24 :=
  Column.one (Ticket.close (t := ⟨true,6,1,23⟩) (by decide +kernel) s16465 s16466 s16467 s16468 s16469 s16470 s16471 s16472 s16473)

theorem row1_6_1 : Row true 6 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s16387 (Column.join s16397 s16398)) (Column.join (Column.join s16408 s16409) (Column.join s16419 s16420))) (Column.join (Column.join (Column.join s16430 s16431) (Column.join s16441 s16442)) (Column.join (Column.join s16452 s16453) (Column.join s16463 s16464)))) (Column.join (Column.join (Column.join s16474 (Column.join s16475 s16476)) (Column.join (Column.join s16477 s16478) (Column.join s16479 s16480))) (Column.join (Column.join (Column.join s16481 s16482) (Column.join s16483 s16484)) (Column.join (Column.join s16485 s16486) (Column.join s16487 s16488))))) (Column.join (Column.join (Column.join (Column.join s16489 (Column.join s16490 s16491)) (Column.join (Column.join s16492 s16493) (Column.join s16494 s16495))) (Column.join (Column.join (Column.join s16496 s16497) (Column.join s16498 s16499)) (Column.join (Column.join s16500 s16501) (Column.join s16502 s16503)))) (Column.join (Column.join (Column.join s16504 (Column.join s16505 s16506)) (Column.join (Column.join s16507 s16508) (Column.join s16509 s16510))) (Column.join (Column.join (Column.join s16511 s16512) (Column.join s16513 s16514)) (Column.join (Column.join s16515 s16516) (Column.join s16517 s16518))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16529 : Column true 6 2 7 8 :=
  Column.one (Ticket.close (t := ⟨true,6,2,7⟩) (by decide +kernel) s16520 s16521 s16522 s16523 s16524 s16525 s16526 s16527 s16528)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16540 : Column true 6 2 11 12 :=
  Column.one (Ticket.close (t := ⟨true,6,2,11⟩) (by decide +kernel) s16531 s16532 s16533 s16534 s16535 s16536 s16537 s16538 s16539)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16551 : Column true 6 2 13 14 :=
  Column.one (Ticket.close (t := ⟨true,6,2,13⟩) (by decide +kernel) s16542 s16543 s16544 s16545 s16546 s16547 s16548 s16549 s16550)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16562 : Column true 6 2 15 16 :=
  Column.one (Ticket.close (t := ⟨true,6,2,15⟩) (by decide +kernel) s16553 s16554 s16555 s16556 s16557 s16558 s16559 s16560 s16561)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16573 : Column true 6 2 19 20 :=
  Column.one (Ticket.close (t := ⟨true,6,2,19⟩) (by decide +kernel) s16564 s16565 s16566 s16567 s16568 s16569 s16570 s16571 s16572)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16584 : Column true 6 2 21 22 :=
  Column.one (Ticket.close (t := ⟨true,6,2,21⟩) (by decide +kernel) s16575 s16576 s16577 s16578 s16579 s16580 s16581 s16582 s16583)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16595 : Column true 6 2 23 24 :=
  Column.one (Ticket.close (t := ⟨true,6,2,23⟩) (by decide +kernel) s16586 s16587 s16588 s16589 s16590 s16591 s16592 s16593 s16594)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16606 : Column true 6 2 25 26 :=
  Column.one (Ticket.close (t := ⟨true,6,2,25⟩) (by decide +kernel) s16597 s16598 s16599 s16600 s16601 s16602 s16603 s16604 s16605)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16617 : Column true 6 2 27 28 :=
  Column.one (Ticket.close (t := ⟨true,6,2,27⟩) (by decide +kernel) s16608 s16609 s16610 s16611 s16612 s16613 s16614 s16615 s16616)

theorem row1_6_2 : Row true 6 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s16519 s16529) (Column.join s16530 s16540)) (Column.join (Column.join s16541 s16551) (Column.join s16552 s16562))) (Column.join (Column.join (Column.join s16563 s16573) (Column.join s16574 s16584)) (Column.join (Column.join s16585 s16595) (Column.join s16596 s16606)))) (Column.join (Column.join (Column.join (Column.join s16607 s16617) (Column.join s16618 s16619)) (Column.join (Column.join s16620 s16621) (Column.join s16622 s16623))) (Column.join (Column.join (Column.join s16624 s16625) (Column.join s16626 s16627)) (Column.join (Column.join s16628 s16629) (Column.join s16630 s16631))))) (Column.join (Column.join (Column.join (Column.join (Column.join s16632 s16633) (Column.join s16634 s16635)) (Column.join (Column.join s16636 s16637) (Column.join s16638 s16639))) (Column.join (Column.join (Column.join s16640 s16641) (Column.join s16642 s16643)) (Column.join (Column.join s16644 s16645) (Column.join s16646 s16647)))) (Column.join (Column.join (Column.join (Column.join s16648 s16649) (Column.join s16650 s16651)) (Column.join (Column.join s16652 s16653) (Column.join s16654 s16655))) (Column.join (Column.join (Column.join s16656 s16657) (Column.join s16658 s16659)) (Column.join (Column.join s16660 s16661) (Column.join s16662 s16663))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16674 : Column true 6 3 7 8 :=
  Column.one (Ticket.close (t := ⟨true,6,3,7⟩) (by decide +kernel) s16665 s16666 s16667 s16668 s16669 s16670 s16671 s16672 s16673)

theorem row1_6_3 : Row true 6 3 :=
  (Column.join (Column.join (Column.join (Column.join s16664 s16674) (Column.join s16675 s16676)) (Column.join (Column.join s16677 s16678) (Column.join s16679 (Column.join s16680 s16681)))) (Column.join (Column.join (Column.join s16682 s16683) (Column.join s16684 s16685)) (Column.join (Column.join s16686 s16687) (Column.join s16688 (Column.join s16689 s16690)))))

theorem vert1_6 : Vertical true 6 7 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_6_0) (Horizontal.one row1_6_1)) (Horizontal.join (Horizontal.one row1_6_2) (Horizontal.one row1_6_3)))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16701 : Column true 7 0 10 11 :=
  Column.one (Ticket.close (t := ⟨true,7,0,10⟩) (by decide +kernel) s16692 s16693 s16694 s16695 s16696 s16697 s16698 s16699 s16700)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16711 : Column true 7 0 11 12 :=
  Column.one (Ticket.close (t := ⟨true,7,0,11⟩) (by decide +kernel) s16702 s16703 s16704 s16705 s16706 s16707 s16708 s16709 s16710)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16722 : Column true 7 0 13 14 :=
  Column.one (Ticket.close (t := ⟨true,7,0,13⟩) (by decide +kernel) s16713 s16714 s16715 s16716 s16717 s16718 s16719 s16720 s16721)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16733 : Column true 7 0 17 18 :=
  Column.one (Ticket.close (t := ⟨true,7,0,17⟩) (by decide +kernel) s16724 s16725 s16726 s16727 s16728 s16729 s16730 s16731 s16732)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16744 : Column true 7 0 19 20 :=
  Column.one (Ticket.close (t := ⟨true,7,0,19⟩) (by decide +kernel) s16735 s16736 s16737 s16738 s16739 s16740 s16741 s16742 s16743)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16755 : Column true 7 0 22 23 :=
  Column.one (Ticket.close (t := ⟨true,7,0,22⟩) (by decide +kernel) s16746 s16747 s16748 s16749 s16750 s16751 s16752 s16753 s16754)

theorem row1_7_0 : Row true 7 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s16691 s16701) (Column.join s16711 (Column.join s16712 s16722))) (Column.join (Column.join s16723 (Column.join s16733 s16734)) (Column.join s16744 (Column.join s16745 s16755)))) (Column.join (Column.join (Column.join s16756 (Column.join s16757 s16758)) (Column.join s16759 (Column.join s16760 s16761))) (Column.join (Column.join s16762 (Column.join s16763 s16764)) (Column.join s16765 (Column.join s16766 s16767))))) (Column.join (Column.join (Column.join (Column.join s16768 s16769) (Column.join s16770 (Column.join s16771 s16772))) (Column.join (Column.join s16773 (Column.join s16774 s16775)) (Column.join s16776 (Column.join s16777 s16778)))) (Column.join (Column.join (Column.join s16779 (Column.join s16780 s16781)) (Column.join s16782 (Column.join s16783 s16784))) (Column.join (Column.join s16785 (Column.join s16786 s16787)) (Column.join s16788 (Column.join s16789 s16790))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16801 : Column true 7 1 8 9 :=
  Column.one (Ticket.close (t := ⟨true,7,1,8⟩) (by decide +kernel) s16792 s16793 s16794 s16795 s16796 s16797 s16798 s16799 s16800)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16811 : Column true 7 1 9 10 :=
  Column.one (Ticket.close (t := ⟨true,7,1,9⟩) (by decide +kernel) s16802 s16803 s16804 s16805 s16806 s16807 s16808 s16809 s16810)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16822 : Column true 7 1 12 13 :=
  Column.one (Ticket.close (t := ⟨true,7,1,12⟩) (by decide +kernel) s16813 s16814 s16815 s16816 s16817 s16818 s16819 s16820 s16821)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16833 : Column true 7 1 14 15 :=
  Column.one (Ticket.close (t := ⟨true,7,1,14⟩) (by decide +kernel) s16824 s16825 s16826 s16827 s16828 s16829 s16830 s16831 s16832)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16844 : Column true 7 1 17 18 :=
  Column.one (Ticket.close (t := ⟨true,7,1,17⟩) (by decide +kernel) s16835 s16836 s16837 s16838 s16839 s16840 s16841 s16842 s16843)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16855 : Column true 7 1 20 21 :=
  Column.one (Ticket.close (t := ⟨true,7,1,20⟩) (by decide +kernel) s16846 s16847 s16848 s16849 s16850 s16851 s16852 s16853 s16854)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16865 : Column true 7 1 21 22 :=
  Column.one (Ticket.close (t := ⟨true,7,1,21⟩) (by decide +kernel) s16856 s16857 s16858 s16859 s16860 s16861 s16862 s16863 s16864)

theorem row1_7_1 : Row true 7 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s16791 (Column.join s16801 s16811)) (Column.join (Column.join s16812 s16822) (Column.join s16823 s16833))) (Column.join (Column.join s16834 (Column.join s16844 s16845)) (Column.join (Column.join s16855 s16865) (Column.join s16866 s16867)))) (Column.join (Column.join (Column.join s16868 (Column.join s16869 s16870)) (Column.join (Column.join s16871 s16872) (Column.join s16873 s16874))) (Column.join (Column.join s16875 (Column.join s16876 s16877)) (Column.join (Column.join s16878 s16879) (Column.join s16880 s16881))))) (Column.join (Column.join (Column.join (Column.join s16882 (Column.join s16883 s16884)) (Column.join (Column.join s16885 s16886) (Column.join s16887 s16888))) (Column.join (Column.join s16889 (Column.join s16890 s16891)) (Column.join (Column.join s16892 s16893) (Column.join s16894 s16895)))) (Column.join (Column.join (Column.join s16896 (Column.join s16897 s16898)) (Column.join (Column.join s16899 s16900) (Column.join s16901 s16902))) (Column.join (Column.join (Column.join s16903 s16904) (Column.join s16905 s16906)) (Column.join (Column.join s16907 s16908) (Column.join s16909 s16910))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16921 : Column true 7 2 9 10 :=
  Column.one (Ticket.close (t := ⟨true,7,2,9⟩) (by decide +kernel) s16912 s16913 s16914 s16915 s16916 s16917 s16918 s16919 s16920)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16932 : Column true 7 2 11 12 :=
  Column.one (Ticket.close (t := ⟨true,7,2,11⟩) (by decide +kernel) s16923 s16924 s16925 s16926 s16927 s16928 s16929 s16930 s16931)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16943 : Column true 7 2 14 15 :=
  Column.one (Ticket.close (t := ⟨true,7,2,14⟩) (by decide +kernel) s16934 s16935 s16936 s16937 s16938 s16939 s16940 s16941 s16942)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16953 : Column true 7 2 15 16 :=
  Column.one (Ticket.close (t := ⟨true,7,2,15⟩) (by decide +kernel) s16944 s16945 s16946 s16947 s16948 s16949 s16950 s16951 s16952)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16964 : Column true 7 2 17 18 :=
  Column.one (Ticket.close (t := ⟨true,7,2,17⟩) (by decide +kernel) s16955 s16956 s16957 s16958 s16959 s16960 s16961 s16962 s16963)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16974 : Column true 7 2 18 19 :=
  Column.one (Ticket.close (t := ⟨true,7,2,18⟩) (by decide +kernel) s16965 s16966 s16967 s16968 s16969 s16970 s16971 s16972 s16973)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s16985 : Column true 7 2 21 22 :=
  Column.one (Ticket.close (t := ⟨true,7,2,21⟩) (by decide +kernel) s16976 s16977 s16978 s16979 s16980 s16981 s16982 s16983 s16984)

theorem row1_7_2 : Row true 7 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s16911 (Column.join s16921 s16922)) (Column.join s16932 (Column.join s16933 s16943))) (Column.join (Column.join s16953 (Column.join s16954 s16964)) (Column.join (Column.join s16974 s16975) (Column.join s16985 s16986)))) (Column.join (Column.join (Column.join s16987 (Column.join s16988 s16989)) (Column.join (Column.join s16990 s16991) (Column.join s16992 s16993))) (Column.join (Column.join s16994 (Column.join s16995 s16996)) (Column.join (Column.join s16997 s16998) (Column.join s16999 s17000))))) (Column.join (Column.join (Column.join (Column.join s17001 (Column.join s17002 s17003)) (Column.join s17004 (Column.join s17005 s17006))) (Column.join (Column.join s17007 (Column.join s17008 s17009)) (Column.join (Column.join s17010 s17011) (Column.join s17012 s17013)))) (Column.join (Column.join (Column.join s17014 (Column.join s17015 s17016)) (Column.join (Column.join s17017 s17018) (Column.join s17019 s17020))) (Column.join (Column.join s17021 (Column.join s17022 s17023)) (Column.join (Column.join s17024 s17025) (Column.join s17026 s17027))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17038 : Column true 7 3 8 9 :=
  Column.one (Ticket.close (t := ⟨true,7,3,8⟩) (by decide +kernel) s17029 s17030 s17031 s17032 s17033 s17034 s17035 s17036 s17037)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17049 : Column true 7 3 10 11 :=
  Column.one (Ticket.close (t := ⟨true,7,3,10⟩) (by decide +kernel) s17040 s17041 s17042 s17043 s17044 s17045 s17046 s17047 s17048)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17060 : Column true 7 3 13 14 :=
  Column.one (Ticket.close (t := ⟨true,7,3,13⟩) (by decide +kernel) s17051 s17052 s17053 s17054 s17055 s17056 s17057 s17058 s17059)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17070 : Column true 7 3 14 15 :=
  Column.one (Ticket.close (t := ⟨true,7,3,14⟩) (by decide +kernel) s17061 s17062 s17063 s17064 s17065 s17066 s17067 s17068 s17069)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17081 : Column true 7 3 16 17 :=
  Column.one (Ticket.close (t := ⟨true,7,3,16⟩) (by decide +kernel) s17072 s17073 s17074 s17075 s17076 s17077 s17078 s17079 s17080)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17091 : Column true 7 3 17 18 :=
  Column.one (Ticket.close (t := ⟨true,7,3,17⟩) (by decide +kernel) s17082 s17083 s17084 s17085 s17086 s17087 s17088 s17089 s17090)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17102 : Column true 7 3 20 21 :=
  Column.one (Ticket.close (t := ⟨true,7,3,20⟩) (by decide +kernel) s17093 s17094 s17095 s17096 s17097 s17098 s17099 s17100 s17101)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17113 : Column true 7 3 22 23 :=
  Column.one (Ticket.close (t := ⟨true,7,3,22⟩) (by decide +kernel) s17104 s17105 s17106 s17107 s17108 s17109 s17110 s17111 s17112)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17124 : Column true 7 3 25 26 :=
  Column.one (Ticket.close (t := ⟨true,7,3,25⟩) (by decide +kernel) s17115 s17116 s17117 s17118 s17119 s17120 s17121 s17122 s17123)

theorem row1_7_3 : Row true 7 3 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s17028 (Column.join s17038 s17039)) (Column.join (Column.join s17049 s17050) (Column.join s17060 s17070))) (Column.join (Column.join s17071 (Column.join s17081 s17091)) (Column.join (Column.join s17092 s17102) (Column.join s17103 s17113)))) (Column.join (Column.join (Column.join s17114 (Column.join s17124 s17125)) (Column.join (Column.join s17126 s17127) (Column.join s17128 s17129))) (Column.join (Column.join (Column.join s17130 s17131) (Column.join s17132 s17133)) (Column.join (Column.join s17134 s17135) (Column.join s17136 s17137))))) (Column.join (Column.join (Column.join (Column.join s17138 (Column.join s17139 s17140)) (Column.join (Column.join s17141 s17142) (Column.join s17143 s17144))) (Column.join (Column.join s17145 (Column.join s17146 s17147)) (Column.join (Column.join s17148 s17149) (Column.join s17150 s17151)))) (Column.join (Column.join (Column.join s17152 (Column.join s17153 s17154)) (Column.join (Column.join s17155 s17156) (Column.join s17157 s17158))) (Column.join (Column.join (Column.join s17159 s17160) (Column.join s17161 s17162)) (Column.join (Column.join s17163 s17164) (Column.join s17165 s17166))))))

theorem vert1_7 : Vertical true 7 8 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_7_0) (Horizontal.one row1_7_1)) (Horizontal.join (Horizontal.one row1_7_2) (Horizontal.one row1_7_3)))

theorem row1_8_0 : Row true 8 0 :=
  s17167

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17178 : Column true 8 1 9 10 :=
  Column.one (Ticket.close (t := ⟨true,8,1,9⟩) (by decide +kernel) s17169 s17170 s17171 s17172 s17173 s17174 s17175 s17176 s17177)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17189 : Column true 8 1 13 14 :=
  Column.one (Ticket.close (t := ⟨true,8,1,13⟩) (by decide +kernel) s17180 s17181 s17182 s17183 s17184 s17185 s17186 s17187 s17188)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17200 : Column true 8 1 15 16 :=
  Column.one (Ticket.close (t := ⟨true,8,1,15⟩) (by decide +kernel) s17191 s17192 s17193 s17194 s17195 s17196 s17197 s17198 s17199)

theorem row1_8_1 : Row true 8 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s17168 s17178) (Column.join s17179 s17189)) (Column.join (Column.join s17190 s17200) (Column.join s17201 s17202))) (Column.join (Column.join (Column.join s17203 s17204) (Column.join s17205 s17206)) (Column.join (Column.join s17207 s17208) (Column.join s17209 s17210)))) (Column.join (Column.join (Column.join (Column.join s17211 s17212) (Column.join s17213 s17214)) (Column.join (Column.join s17215 s17216) (Column.join s17217 s17218))) (Column.join (Column.join (Column.join s17219 s17220) (Column.join s17221 s17222)) (Column.join (Column.join s17223 s17224) (Column.join s17225 (Column.join s17226 s17227))))))

theorem row1_8_2 : Row true 8 2 :=
  s17228

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17239 : Column true 8 3 11 12 :=
  Column.one (Ticket.close (t := ⟨true,8,3,11⟩) (by decide +kernel) s17230 s17231 s17232 s17233 s17234 s17235 s17236 s17237 s17238)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17250 : Column true 8 3 13 14 :=
  Column.one (Ticket.close (t := ⟨true,8,3,13⟩) (by decide +kernel) s17241 s17242 s17243 s17244 s17245 s17246 s17247 s17248 s17249)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17261 : Column true 8 3 17 18 :=
  Column.one (Ticket.close (t := ⟨true,8,3,17⟩) (by decide +kernel) s17252 s17253 s17254 s17255 s17256 s17257 s17258 s17259 s17260)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17272 : Column true 8 3 19 20 :=
  Column.one (Ticket.close (t := ⟨true,8,3,19⟩) (by decide +kernel) s17263 s17264 s17265 s17266 s17267 s17268 s17269 s17270 s17271)

theorem row1_8_3 : Row true 8 3 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s17229 s17239) (Column.join s17240 s17250)) (Column.join (Column.join s17251 s17261) (Column.join s17262 s17272))) (Column.join (Column.join (Column.join s17273 s17274) (Column.join s17275 s17276)) (Column.join (Column.join s17277 s17278) (Column.join s17279 s17280)))) (Column.join (Column.join (Column.join (Column.join s17281 s17282) (Column.join s17283 s17284)) (Column.join (Column.join s17285 s17286) (Column.join s17287 s17288))) (Column.join (Column.join (Column.join s17289 s17290) (Column.join s17291 s17292)) (Column.join (Column.join s17293 s17294) (Column.join s17295 (Column.join s17296 s17297))))))

theorem row1_8_4 : Row true 8 4 :=
  s17298

theorem vert1_8 : Vertical true 8 9 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_8_0) (Horizontal.one row1_8_1)) (Horizontal.join (Horizontal.one row1_8_2) (Horizontal.join (Horizontal.one row1_8_3) (Horizontal.one row1_8_4))))

theorem row1_9_0 : Row true 9 0 :=
  s17299

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17310 : Column true 9 1 10 11 :=
  Column.one (Ticket.close (t := ⟨true,9,1,10⟩) (by decide +kernel) s17301 s17302 s17303 s17304 s17305 s17306 s17307 s17308 s17309)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17321 : Column true 9 1 12 13 :=
  Column.one (Ticket.close (t := ⟨true,9,1,12⟩) (by decide +kernel) s17312 s17313 s17314 s17315 s17316 s17317 s17318 s17319 s17320)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17332 : Column true 9 1 15 16 :=
  Column.one (Ticket.close (t := ⟨true,9,1,15⟩) (by decide +kernel) s17323 s17324 s17325 s17326 s17327 s17328 s17329 s17330 s17331)

theorem row1_9_1 : Row true 9 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s17300 (Column.join s17310 s17311)) (Column.join s17321 (Column.join s17322 s17332))) (Column.join (Column.join s17333 (Column.join s17334 s17335)) (Column.join s17336 (Column.join s17337 s17338)))) (Column.join (Column.join (Column.join s17339 (Column.join s17340 s17341)) (Column.join s17342 (Column.join s17343 s17344))) (Column.join (Column.join s17345 (Column.join s17346 s17347)) (Column.join (Column.join s17348 s17349) (Column.join s17350 s17351))))) (Column.join (Column.join (Column.join (Column.join s17352 (Column.join s17353 s17354)) (Column.join s17355 (Column.join s17356 s17357))) (Column.join (Column.join s17358 (Column.join s17359 s17360)) (Column.join (Column.join s17361 s17362) (Column.join s17363 s17364)))) (Column.join (Column.join (Column.join s17365 (Column.join s17366 s17367)) (Column.join s17368 (Column.join s17369 s17370))) (Column.join (Column.join s17371 (Column.join s17372 s17373)) (Column.join (Column.join s17374 s17375) (Column.join s17376 s17377))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17387 : Column true 9 2 9 10 :=
  Column.one (Ticket.close (t := ⟨true,9,2,9⟩) (by decide +kernel) s17378 s17379 s17380 s17381 s17382 s17383 s17384 s17385 s17386)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17397 : Column true 9 2 10 11 :=
  Column.one (Ticket.close (t := ⟨true,9,2,10⟩) (by decide +kernel) s17388 s17389 s17390 s17391 s17392 s17393 s17394 s17395 s17396)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17407 : Column true 9 2 11 12 :=
  Column.one (Ticket.close (t := ⟨true,9,2,11⟩) (by decide +kernel) s17398 s17399 s17400 s17401 s17402 s17403 s17404 s17405 s17406)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17418 : Column true 9 2 13 14 :=
  Column.one (Ticket.close (t := ⟨true,9,2,13⟩) (by decide +kernel) s17409 s17410 s17411 s17412 s17413 s17414 s17415 s17416 s17417)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17428 : Column true 9 2 14 15 :=
  Column.one (Ticket.close (t := ⟨true,9,2,14⟩) (by decide +kernel) s17419 s17420 s17421 s17422 s17423 s17424 s17425 s17426 s17427)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17438 : Column true 9 2 15 16 :=
  Column.one (Ticket.close (t := ⟨true,9,2,15⟩) (by decide +kernel) s17429 s17430 s17431 s17432 s17433 s17434 s17435 s17436 s17437)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17449 : Column true 9 2 17 18 :=
  Column.one (Ticket.close (t := ⟨true,9,2,17⟩) (by decide +kernel) s17440 s17441 s17442 s17443 s17444 s17445 s17446 s17447 s17448)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17459 : Column true 9 2 18 19 :=
  Column.one (Ticket.close (t := ⟨true,9,2,18⟩) (by decide +kernel) s17450 s17451 s17452 s17453 s17454 s17455 s17456 s17457 s17458)

theorem row1_9_2 : Row true 9 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s17387 (Column.join s17397 s17407)) (Column.join s17408 (Column.join s17418 s17428))) (Column.join (Column.join s17438 (Column.join s17439 s17449)) (Column.join (Column.join s17459 s17460) (Column.join s17461 s17462)))) (Column.join (Column.join (Column.join s17463 (Column.join s17464 s17465)) (Column.join (Column.join s17466 s17467) (Column.join s17468 s17469))) (Column.join (Column.join s17470 (Column.join s17471 s17472)) (Column.join (Column.join s17473 s17474) (Column.join s17475 s17476))))) (Column.join (Column.join (Column.join (Column.join s17477 (Column.join s17478 s17479)) (Column.join s17480 (Column.join s17481 s17482))) (Column.join (Column.join s17483 (Column.join s17484 s17485)) (Column.join (Column.join s17486 s17487) (Column.join s17488 s17489)))) (Column.join (Column.join (Column.join s17490 (Column.join s17491 s17492)) (Column.join (Column.join s17493 s17494) (Column.join s17495 s17496))) (Column.join (Column.join s17497 (Column.join s17498 s17499)) (Column.join (Column.join s17500 s17501) (Column.join s17502 s17503))))))

theorem row1_9_3 : Row true 9 3 :=
  s17504

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17514 : Column true 9 4 9 10 :=
  Column.one (Ticket.close (t := ⟨true,9,4,9⟩) (by decide +kernel) s17505 s17506 s17507 s17508 s17509 s17510 s17511 s17512 s17513)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17524 : Column true 9 4 10 11 :=
  Column.one (Ticket.close (t := ⟨true,9,4,10⟩) (by decide +kernel) s17515 s17516 s17517 s17518 s17519 s17520 s17521 s17522 s17523)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17534 : Column true 9 4 11 12 :=
  Column.one (Ticket.close (t := ⟨true,9,4,11⟩) (by decide +kernel) s17525 s17526 s17527 s17528 s17529 s17530 s17531 s17532 s17533)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17545 : Column true 9 4 13 14 :=
  Column.one (Ticket.close (t := ⟨true,9,4,13⟩) (by decide +kernel) s17536 s17537 s17538 s17539 s17540 s17541 s17542 s17543 s17544)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17555 : Column true 9 4 14 15 :=
  Column.one (Ticket.close (t := ⟨true,9,4,14⟩) (by decide +kernel) s17546 s17547 s17548 s17549 s17550 s17551 s17552 s17553 s17554)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17565 : Column true 9 4 15 16 :=
  Column.one (Ticket.close (t := ⟨true,9,4,15⟩) (by decide +kernel) s17556 s17557 s17558 s17559 s17560 s17561 s17562 s17563 s17564)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17576 : Column true 9 4 17 18 :=
  Column.one (Ticket.close (t := ⟨true,9,4,17⟩) (by decide +kernel) s17567 s17568 s17569 s17570 s17571 s17572 s17573 s17574 s17575)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17586 : Column true 9 4 18 19 :=
  Column.one (Ticket.close (t := ⟨true,9,4,18⟩) (by decide +kernel) s17577 s17578 s17579 s17580 s17581 s17582 s17583 s17584 s17585)

theorem row1_9_4 : Row true 9 4 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s17514 (Column.join s17524 s17534)) (Column.join s17535 (Column.join s17545 s17555))) (Column.join (Column.join s17565 (Column.join s17566 s17576)) (Column.join (Column.join s17586 s17587) (Column.join s17588 s17589)))) (Column.join (Column.join (Column.join s17590 (Column.join s17591 s17592)) (Column.join s17593 (Column.join s17594 s17595))) (Column.join (Column.join s17596 (Column.join s17597 s17598)) (Column.join (Column.join s17599 s17600) (Column.join s17601 s17602))))) (Column.join (Column.join (Column.join (Column.join s17603 (Column.join s17604 s17605)) (Column.join s17606 (Column.join s17607 s17608))) (Column.join (Column.join s17609 (Column.join s17610 s17611)) (Column.join (Column.join s17612 s17613) (Column.join s17614 s17615)))) (Column.join (Column.join (Column.join s17616 (Column.join s17617 s17618)) (Column.join (Column.join s17619 s17620) (Column.join s17621 s17622))) (Column.join (Column.join s17623 (Column.join s17624 s17625)) (Column.join (Column.join s17626 s17627) (Column.join s17628 s17629))))))

theorem vert1_9 : Vertical true 9 10 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_9_0) (Horizontal.one row1_9_1)) (Horizontal.join (Horizontal.one row1_9_2) (Horizontal.join (Horizontal.one row1_9_3) (Horizontal.one row1_9_4))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17640 : Column true 10 0 11 12 :=
  Column.one (Ticket.close (t := ⟨true,10,0,11⟩) (by decide +kernel) s17631 s17632 s17633 s17634 s17635 s17636 s17637 s17638 s17639)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17651 : Column true 10 0 13 14 :=
  Column.one (Ticket.close (t := ⟨true,10,0,13⟩) (by decide +kernel) s17642 s17643 s17644 s17645 s17646 s17647 s17648 s17649 s17650)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17662 : Column true 10 0 17 18 :=
  Column.one (Ticket.close (t := ⟨true,10,0,17⟩) (by decide +kernel) s17653 s17654 s17655 s17656 s17657 s17658 s17659 s17660 s17661)

theorem row1_10_0 : Row true 10 0 :=
  (Column.join (Column.join (Column.join (Column.join s17630 s17640) (Column.join s17641 (Column.join s17651 s17652))) (Column.join (Column.join s17662 (Column.join s17663 s17664)) (Column.join s17665 (Column.join s17666 s17667)))) (Column.join (Column.join (Column.join s17668 (Column.join s17669 s17670)) (Column.join s17671 (Column.join s17672 s17673))) (Column.join (Column.join s17674 (Column.join s17675 s17676)) (Column.join s17677 (Column.join s17678 s17679)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17690 : Column true 10 1 11 12 :=
  Column.one (Ticket.close (t := ⟨true,10,1,11⟩) (by decide +kernel) s17681 s17682 s17683 s17684 s17685 s17686 s17687 s17688 s17689)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17701 : Column true 10 1 15 16 :=
  Column.one (Ticket.close (t := ⟨true,10,1,15⟩) (by decide +kernel) s17692 s17693 s17694 s17695 s17696 s17697 s17698 s17699 s17700)

theorem row1_10_1 : Row true 10 1 :=
  (Column.join (Column.join (Column.join (Column.join s17680 s17690) (Column.join s17691 (Column.join s17701 s17702))) (Column.join (Column.join s17703 (Column.join s17704 s17705)) (Column.join s17706 (Column.join s17707 s17708)))) (Column.join (Column.join (Column.join s17709 s17710) (Column.join s17711 (Column.join s17712 s17713))) (Column.join (Column.join s17714 (Column.join s17715 s17716)) (Column.join s17717 (Column.join s17718 s17719)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17730 : Column true 10 2 11 12 :=
  Column.one (Ticket.close (t := ⟨true,10,2,11⟩) (by decide +kernel) s17721 s17722 s17723 s17724 s17725 s17726 s17727 s17728 s17729)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17741 : Column true 10 2 15 16 :=
  Column.one (Ticket.close (t := ⟨true,10,2,15⟩) (by decide +kernel) s17732 s17733 s17734 s17735 s17736 s17737 s17738 s17739 s17740)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17752 : Column true 10 2 17 18 :=
  Column.one (Ticket.close (t := ⟨true,10,2,17⟩) (by decide +kernel) s17743 s17744 s17745 s17746 s17747 s17748 s17749 s17750 s17751)

theorem row1_10_2 : Row true 10 2 :=
  (Column.join (Column.join (Column.join (Column.join s17720 (Column.join s17730 s17731)) (Column.join (Column.join s17741 s17742) (Column.join s17752 s17753))) (Column.join (Column.join s17754 (Column.join s17755 s17756)) (Column.join (Column.join s17757 s17758) (Column.join s17759 s17760)))) (Column.join (Column.join (Column.join s17761 (Column.join s17762 s17763)) (Column.join (Column.join s17764 s17765) (Column.join s17766 s17767))) (Column.join (Column.join s17768 (Column.join s17769 s17770)) (Column.join (Column.join s17771 s17772) (Column.join s17773 s17774)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17785 : Column true 10 3 11 12 :=
  Column.one (Ticket.close (t := ⟨true,10,3,11⟩) (by decide +kernel) s17776 s17777 s17778 s17779 s17780 s17781 s17782 s17783 s17784)

theorem row1_10_3 : Row true 10 3 :=
  (Column.join (Column.join (Column.join (Column.join s17775 s17785) (Column.join s17786 (Column.join s17787 s17788))) (Column.join (Column.join s17789 (Column.join s17790 s17791)) (Column.join s17792 (Column.join s17793 s17794)))) (Column.join (Column.join (Column.join s17795 s17796) (Column.join s17797 (Column.join s17798 s17799))) (Column.join (Column.join s17800 (Column.join s17801 s17802)) (Column.join s17803 (Column.join s17804 s17805)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17816 : Column true 10 4 11 12 :=
  Column.one (Ticket.close (t := ⟨true,10,4,11⟩) (by decide +kernel) s17807 s17808 s17809 s17810 s17811 s17812 s17813 s17814 s17815)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17827 : Column true 10 4 15 16 :=
  Column.one (Ticket.close (t := ⟨true,10,4,15⟩) (by decide +kernel) s17818 s17819 s17820 s17821 s17822 s17823 s17824 s17825 s17826)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17838 : Column true 10 4 17 18 :=
  Column.one (Ticket.close (t := ⟨true,10,4,17⟩) (by decide +kernel) s17829 s17830 s17831 s17832 s17833 s17834 s17835 s17836 s17837)

theorem row1_10_4 : Row true 10 4 :=
  (Column.join (Column.join (Column.join (Column.join s17806 (Column.join s17816 s17817)) (Column.join s17827 (Column.join s17828 s17838))) (Column.join (Column.join s17839 (Column.join s17840 s17841)) (Column.join (Column.join s17842 s17843) (Column.join s17844 s17845)))) (Column.join (Column.join (Column.join s17846 (Column.join s17847 s17848)) (Column.join (Column.join s17849 s17850) (Column.join s17851 s17852))) (Column.join (Column.join s17853 (Column.join s17854 s17855)) (Column.join (Column.join s17856 s17857) (Column.join s17858 s17859)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17870 : Column true 10 5 11 12 :=
  Column.one (Ticket.close (t := ⟨true,10,5,11⟩) (by decide +kernel) s17861 s17862 s17863 s17864 s17865 s17866 s17867 s17868 s17869)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17881 : Column true 10 5 17 18 :=
  Column.one (Ticket.close (t := ⟨true,10,5,17⟩) (by decide +kernel) s17872 s17873 s17874 s17875 s17876 s17877 s17878 s17879 s17880)

theorem row1_10_5 : Row true 10 5 :=
  (Column.join (Column.join (Column.join (Column.join s17860 s17870) (Column.join s17871 s17881)) (Column.join (Column.join s17882 s17883) (Column.join s17884 (Column.join s17885 s17886)))) (Column.join (Column.join (Column.join s17887 s17888) (Column.join s17889 (Column.join s17890 s17891))) (Column.join (Column.join s17892 s17893) (Column.join s17894 (Column.join s17895 s17896)))))

theorem vert1_10 : Vertical true 10 11 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_10_0) (Horizontal.join (Horizontal.one row1_10_1) (Horizontal.one row1_10_2))) (Horizontal.join (Horizontal.one row1_10_3) (Horizontal.join (Horizontal.one row1_10_4) (Horizontal.one row1_10_5))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17907 : Column true 11 0 13 14 :=
  Column.one (Ticket.close (t := ⟨true,11,0,13⟩) (by decide +kernel) s17898 s17899 s17900 s17901 s17902 s17903 s17904 s17905 s17906)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17917 : Column true 11 0 14 15 :=
  Column.one (Ticket.close (t := ⟨true,11,0,14⟩) (by decide +kernel) s17908 s17909 s17910 s17911 s17912 s17913 s17914 s17915 s17916)

theorem row1_11_0 : Row true 11 0 :=
  (Column.join (Column.join (Column.join (Column.join s17897 (Column.join s17907 s17917)) (Column.join s17918 (Column.join s17919 s17920))) (Column.join (Column.join s17921 (Column.join s17922 s17923)) (Column.join (Column.join s17924 s17925) (Column.join s17926 s17927)))) (Column.join (Column.join (Column.join s17928 (Column.join s17929 s17930)) (Column.join (Column.join s17931 s17932) (Column.join s17933 s17934))) (Column.join (Column.join s17935 (Column.join s17936 s17937)) (Column.join (Column.join s17938 s17939) (Column.join s17940 s17941)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17952 : Column true 11 1 12 13 :=
  Column.one (Ticket.close (t := ⟨true,11,1,12⟩) (by decide +kernel) s17943 s17944 s17945 s17946 s17947 s17948 s17949 s17950 s17951)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s17962 : Column true 11 1 13 14 :=
  Column.one (Ticket.close (t := ⟨true,11,1,13⟩) (by decide +kernel) s17953 s17954 s17955 s17956 s17957 s17958 s17959 s17960 s17961)

theorem row1_11_1 : Row true 11 1 :=
  (Column.join (Column.join (Column.join (Column.join s17942 (Column.join s17952 s17962)) (Column.join (Column.join s17963 s17964) (Column.join s17965 s17966))) (Column.join (Column.join (Column.join s17967 s17968) (Column.join s17969 s17970)) (Column.join (Column.join s17971 s17972) (Column.join s17973 s17974)))) (Column.join (Column.join (Column.join s17975 (Column.join s17976 s17977)) (Column.join (Column.join s17978 s17979) (Column.join s17980 s17981))) (Column.join (Column.join (Column.join s17982 s17983) (Column.join s17984 s17985)) (Column.join (Column.join s17986 s17987) (Column.join s17988 s17989)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18000 : Column true 11 2 13 14 :=
  Column.one (Ticket.close (t := ⟨true,11,2,13⟩) (by decide +kernel) s17991 s17992 s17993 s17994 s17995 s17996 s17997 s17998 s17999)

theorem row1_11_2 : Row true 11 2 :=
  (Column.join (Column.join (Column.join (Column.join s17990 (Column.join s18000 s18001)) (Column.join (Column.join s18002 s18003) (Column.join s18004 s18005))) (Column.join (Column.join (Column.join s18006 s18007) (Column.join s18008 s18009)) (Column.join (Column.join s18010 s18011) (Column.join s18012 s18013)))) (Column.join (Column.join (Column.join s18014 (Column.join s18015 s18016)) (Column.join (Column.join s18017 s18018) (Column.join s18019 s18020))) (Column.join (Column.join (Column.join s18021 s18022) (Column.join s18023 s18024)) (Column.join (Column.join s18025 s18026) (Column.join s18027 s18028)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18039 : Column true 11 3 13 14 :=
  Column.one (Ticket.close (t := ⟨true,11,3,13⟩) (by decide +kernel) s18030 s18031 s18032 s18033 s18034 s18035 s18036 s18037 s18038)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18049 : Column true 11 3 14 15 :=
  Column.one (Ticket.close (t := ⟨true,11,3,14⟩) (by decide +kernel) s18040 s18041 s18042 s18043 s18044 s18045 s18046 s18047 s18048)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18060 : Column true 11 3 17 18 :=
  Column.one (Ticket.close (t := ⟨true,11,3,17⟩) (by decide +kernel) s18051 s18052 s18053 s18054 s18055 s18056 s18057 s18058 s18059)

theorem row1_11_3 : Row true 11 3 :=
  (Column.join (Column.join (Column.join (Column.join s18029 (Column.join s18039 s18049)) (Column.join (Column.join s18050 s18060) (Column.join s18061 s18062))) (Column.join (Column.join (Column.join s18063 s18064) (Column.join s18065 s18066)) (Column.join (Column.join s18067 s18068) (Column.join s18069 s18070)))) (Column.join (Column.join (Column.join s18071 (Column.join s18072 s18073)) (Column.join (Column.join s18074 s18075) (Column.join s18076 s18077))) (Column.join (Column.join (Column.join s18078 s18079) (Column.join s18080 s18081)) (Column.join (Column.join s18082 s18083) (Column.join s18084 s18085)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18096 : Column true 11 4 13 14 :=
  Column.one (Ticket.close (t := ⟨true,11,4,13⟩) (by decide +kernel) s18087 s18088 s18089 s18090 s18091 s18092 s18093 s18094 s18095)

theorem row1_11_4 : Row true 11 4 :=
  (Column.join (Column.join (Column.join (Column.join s18086 (Column.join s18096 s18097)) (Column.join (Column.join s18098 s18099) (Column.join s18100 s18101))) (Column.join (Column.join s18102 (Column.join s18103 s18104)) (Column.join (Column.join s18105 s18106) (Column.join s18107 s18108)))) (Column.join (Column.join (Column.join s18109 (Column.join s18110 s18111)) (Column.join (Column.join s18112 s18113) (Column.join s18114 s18115))) (Column.join (Column.join (Column.join s18116 s18117) (Column.join s18118 s18119)) (Column.join (Column.join s18120 s18121) (Column.join s18122 s18123)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18134 : Column true 11 5 12 13 :=
  Column.one (Ticket.close (t := ⟨true,11,5,12⟩) (by decide +kernel) s18125 s18126 s18127 s18128 s18129 s18130 s18131 s18132 s18133)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18144 : Column true 11 5 13 14 :=
  Column.one (Ticket.close (t := ⟨true,11,5,13⟩) (by decide +kernel) s18135 s18136 s18137 s18138 s18139 s18140 s18141 s18142 s18143)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18155 : Column true 11 5 16 17 :=
  Column.one (Ticket.close (t := ⟨true,11,5,16⟩) (by decide +kernel) s18146 s18147 s18148 s18149 s18150 s18151 s18152 s18153 s18154)

theorem row1_11_5 : Row true 11 5 :=
  (Column.join (Column.join (Column.join (Column.join s18124 (Column.join s18134 s18144)) (Column.join (Column.join s18145 s18155) (Column.join s18156 s18157))) (Column.join (Column.join (Column.join s18158 s18159) (Column.join s18160 s18161)) (Column.join (Column.join s18162 s18163) (Column.join s18164 s18165)))) (Column.join (Column.join (Column.join s18166 (Column.join s18167 s18168)) (Column.join (Column.join s18169 s18170) (Column.join s18171 s18172))) (Column.join (Column.join (Column.join s18173 s18174) (Column.join s18175 s18176)) (Column.join (Column.join s18177 s18178) (Column.join s18179 s18180)))))

theorem vert1_11 : Vertical true 11 12 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_11_0) (Horizontal.join (Horizontal.one row1_11_1) (Horizontal.one row1_11_2))) (Horizontal.join (Horizontal.one row1_11_3) (Horizontal.join (Horizontal.one row1_11_4) (Horizontal.one row1_11_5))))

theorem row1_12_0 : Row true 12 0 :=
  s18181

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18192 : Column true 12 1 13 14 :=
  Column.one (Ticket.close (t := ⟨true,12,1,13⟩) (by decide +kernel) s18183 s18184 s18185 s18186 s18187 s18188 s18189 s18190 s18191)

theorem row1_12_1 : Row true 12 1 :=
  (Column.join (Column.join (Column.join (Column.join s18182 (Column.join s18192 s18193)) (Column.join s18194 (Column.join s18195 s18196))) (Column.join (Column.join s18197 (Column.join s18198 s18199)) (Column.join s18200 (Column.join s18201 s18202)))) (Column.join (Column.join (Column.join s18203 (Column.join s18204 s18205)) (Column.join s18206 (Column.join s18207 s18208))) (Column.join (Column.join s18209 (Column.join s18210 s18211)) (Column.join s18212 (Column.join s18213 s18214)))))

theorem row1_12_2 : Row true 12 2 :=
  s18215

theorem row1_12_3 : Row true 12 3 :=
  (Column.join (Column.join s18216 s18217) (Column.join s18218 (Column.join s18219 s18220)))

theorem row1_12_4 : Row true 12 4 :=
  s18221

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18232 : Column true 12 5 13 14 :=
  Column.one (Ticket.close (t := ⟨true,12,5,13⟩) (by decide +kernel) s18223 s18224 s18225 s18226 s18227 s18228 s18229 s18230 s18231)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18243 : Column true 12 5 15 16 :=
  Column.one (Ticket.close (t := ⟨true,12,5,15⟩) (by decide +kernel) s18234 s18235 s18236 s18237 s18238 s18239 s18240 s18241 s18242)

theorem row1_12_5 : Row true 12 5 :=
  (Column.join (Column.join (Column.join (Column.join s18222 (Column.join s18232 s18233)) (Column.join s18243 (Column.join s18244 s18245))) (Column.join (Column.join s18246 (Column.join s18247 s18248)) (Column.join (Column.join s18249 s18250) (Column.join s18251 s18252)))) (Column.join (Column.join (Column.join s18253 (Column.join s18254 s18255)) (Column.join s18256 (Column.join s18257 s18258))) (Column.join (Column.join s18259 (Column.join s18260 s18261)) (Column.join (Column.join s18262 s18263) (Column.join s18264 s18265)))))

theorem row1_12_6 : Row true 12 6 :=
  s18266

theorem vert1_12 : Vertical true 12 13 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_12_0) (Horizontal.join (Horizontal.one row1_12_1) (Horizontal.one row1_12_2))) (Horizontal.join (Horizontal.join (Horizontal.one row1_12_3) (Horizontal.one row1_12_4)) (Horizontal.join (Horizontal.one row1_12_5) (Horizontal.one row1_12_6))))

theorem row1_13_0 : Row true 13 0 :=
  (Column.join (Column.join (Column.join (Column.join s18267 s18268) (Column.join s18269 (Column.join s18270 s18271))) (Column.join (Column.join s18272 s18273) (Column.join s18274 (Column.join s18275 s18276)))) (Column.join (Column.join (Column.join s18277 s18278) (Column.join s18279 (Column.join s18280 s18281))) (Column.join (Column.join s18282 s18283) (Column.join s18284 (Column.join s18285 s18286)))))

theorem row1_13_1 : Row true 13 1 :=
  (Column.join (Column.join (Column.join (Column.join s18287 s18288) (Column.join s18289 (Column.join s18290 s18291))) (Column.join (Column.join s18292 s18293) (Column.join s18294 (Column.join s18295 s18296)))) (Column.join (Column.join (Column.join s18297 s18298) (Column.join s18299 (Column.join s18300 s18301))) (Column.join (Column.join s18302 (Column.join s18303 s18304)) (Column.join s18305 (Column.join s18306 s18307)))))

theorem row1_13_2 : Row true 13 2 :=
  (Column.join (Column.join (Column.join (Column.join s18308 s18309) (Column.join s18310 (Column.join s18311 s18312))) (Column.join (Column.join s18313 (Column.join s18314 s18315)) (Column.join s18316 (Column.join s18317 s18318)))) (Column.join (Column.join (Column.join s18319 s18320) (Column.join s18321 (Column.join s18322 s18323))) (Column.join (Column.join s18324 (Column.join s18325 s18326)) (Column.join s18327 (Column.join s18328 s18329)))))

theorem row1_13_3 : Row true 13 3 :=
  (Column.join (Column.join (Column.join (Column.join s18330 s18331) (Column.join s18332 (Column.join s18333 s18334))) (Column.join (Column.join s18335 (Column.join s18336 s18337)) (Column.join s18338 (Column.join s18339 s18340)))) (Column.join (Column.join (Column.join s18341 s18342) (Column.join s18343 (Column.join s18344 s18345))) (Column.join (Column.join s18346 (Column.join s18347 s18348)) (Column.join s18349 (Column.join s18350 s18351)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18362 : Column true 13 4 14 15 :=
  Column.one (Ticket.close (t := ⟨true,13,4,14⟩) (by decide +kernel) s18353 s18354 s18355 s18356 s18357 s18358 s18359 s18360 s18361)

theorem row1_13_4 : Row true 13 4 :=
  (Column.join (Column.join (Column.join (Column.join s18352 (Column.join s18362 s18363)) (Column.join s18364 (Column.join s18365 s18366))) (Column.join (Column.join s18367 (Column.join s18368 s18369)) (Column.join s18370 (Column.join s18371 s18372)))) (Column.join (Column.join (Column.join s18373 (Column.join s18374 s18375)) (Column.join s18376 (Column.join s18377 s18378))) (Column.join (Column.join s18379 (Column.join s18380 s18381)) (Column.join s18382 (Column.join s18383 s18384)))))

theorem row1_13_5 : Row true 13 5 :=
  (Column.join (Column.join (Column.join (Column.join s18385 (Column.join s18386 s18387)) (Column.join s18388 (Column.join s18389 s18390))) (Column.join (Column.join s18391 (Column.join s18392 s18393)) (Column.join s18394 (Column.join s18395 s18396)))) (Column.join (Column.join (Column.join s18397 (Column.join s18398 s18399)) (Column.join s18400 (Column.join s18401 s18402))) (Column.join (Column.join s18403 (Column.join s18404 s18405)) (Column.join s18406 (Column.join s18407 s18408)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18418 : Column true 13 6 13 14 :=
  Column.one (Ticket.close (t := ⟨true,13,6,13⟩) (by decide +kernel) s18409 s18410 s18411 s18412 s18413 s18414 s18415 s18416 s18417)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18428 : Column true 13 6 14 15 :=
  Column.one (Ticket.close (t := ⟨true,13,6,14⟩) (by decide +kernel) s18419 s18420 s18421 s18422 s18423 s18424 s18425 s18426 s18427)

theorem row1_13_6 : Row true 13 6 :=
  (Column.join (Column.join (Column.join (Column.join s18418 (Column.join s18428 s18429)) (Column.join s18430 (Column.join s18431 s18432))) (Column.join (Column.join s18433 (Column.join s18434 s18435)) (Column.join s18436 (Column.join s18437 s18438)))) (Column.join (Column.join (Column.join s18439 (Column.join s18440 s18441)) (Column.join s18442 (Column.join s18443 s18444))) (Column.join (Column.join s18445 (Column.join s18446 s18447)) (Column.join s18448 (Column.join s18449 s18450)))))

theorem vert1_13 : Vertical true 13 14 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row1_13_0) (Horizontal.join (Horizontal.one row1_13_1) (Horizontal.one row1_13_2))) (Horizontal.join (Horizontal.join (Horizontal.one row1_13_3) (Horizontal.one row1_13_4)) (Horizontal.join (Horizontal.one row1_13_5) (Horizontal.one row1_13_6))))

theorem row1_14_0 : Row true 14 0 :=
  (Column.join (Column.join (Column.join s18451 (Column.join s18452 s18453)) (Column.join s18454 (Column.join s18455 s18456))) (Column.join (Column.join s18457 (Column.join s18458 s18459)) (Column.join s18460 (Column.join s18461 s18462))))

theorem row1_14_1 : Row true 14 1 :=
  (Column.join (Column.join (Column.join s18463 (Column.join s18464 s18465)) (Column.join s18466 (Column.join s18467 s18468))) (Column.join (Column.join s18469 (Column.join s18470 s18471)) (Column.join (Column.join s18472 s18473) (Column.join s18474 s18475))))

theorem row1_14_2 : Row true 14 2 :=
  (Column.join (Column.join (Column.join s18476 (Column.join s18477 s18478)) (Column.join s18479 (Column.join s18480 s18481))) (Column.join (Column.join s18482 (Column.join s18483 s18484)) (Column.join (Column.join s18485 s18486) (Column.join s18487 s18488))))

theorem row1_14_3 : Row true 14 3 :=
  (Column.join (Column.join (Column.join s18489 (Column.join s18490 s18491)) (Column.join s18492 (Column.join s18493 s18494))) (Column.join (Column.join s18495 (Column.join s18496 s18497)) (Column.join (Column.join s18498 s18499) (Column.join s18500 s18501))))

theorem row1_14_4 : Row true 14 4 :=
  (Column.join (Column.join (Column.join s18502 (Column.join s18503 s18504)) (Column.join (Column.join s18505 s18506) (Column.join s18507 s18508))) (Column.join (Column.join s18509 (Column.join s18510 s18511)) (Column.join (Column.join s18512 s18513) (Column.join s18514 s18515))))

theorem row1_14_5 : Row true 14 5 :=
  (Column.join (Column.join (Column.join s18516 (Column.join s18517 s18518)) (Column.join s18519 (Column.join s18520 s18521))) (Column.join (Column.join s18522 (Column.join s18523 s18524)) (Column.join (Column.join s18525 s18526) (Column.join s18527 s18528))))

theorem row1_14_6 : Row true 14 6 :=
  (Column.join (Column.join (Column.join (Column.join s18529 s18530) (Column.join s18531 s18532)) (Column.join (Column.join s18533 s18534) (Column.join s18535 s18536))) (Column.join (Column.join (Column.join s18537 s18538) (Column.join s18539 s18540)) (Column.join (Column.join s18541 s18542) (Column.join s18543 (Column.join s18544 s18545)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s18556 : Column true 14 7 15 16 :=
  Column.one (Ticket.close (t := ⟨true,14,7,15⟩) (by decide +kernel) s18547 s18548 s18549 s18550 s18551 s18552 s18553 s18554 s18555)

theorem row1_14_7 : Row true 14 7 :=
  (Column.join (Column.join (Column.join s18546 (Column.join s18556 s18557)) (Column.join (Column.join s18558 s18559) (Column.join s18560 s18561))) (Column.join (Column.join s18562 (Column.join s18563 s18564)) (Column.join (Column.join s18565 s18566) (Column.join s18567 s18568))))

theorem vert1_14 : Vertical true 14 15 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_14_0) (Horizontal.one row1_14_1)) (Horizontal.join (Horizontal.one row1_14_2) (Horizontal.one row1_14_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_14_4) (Horizontal.one row1_14_5)) (Horizontal.join (Horizontal.one row1_14_6) (Horizontal.one row1_14_7))))

theorem row1_15_0 : Row true 15 0 :=
  (Column.join (Column.join s18569 s18570) (Column.join s18571 (Column.join s18572 s18573)))

theorem row1_15_1 : Row true 15 1 :=
  (Column.join (Column.join (Column.join (Column.join s18574 (Column.join s18575 s18576)) (Column.join s18577 (Column.join s18578 s18579))) (Column.join (Column.join s18580 (Column.join s18581 s18582)) (Column.join s18583 (Column.join s18584 s18585)))) (Column.join (Column.join (Column.join s18586 (Column.join s18587 s18588)) (Column.join s18589 (Column.join s18590 s18591))) (Column.join (Column.join s18592 (Column.join s18593 s18594)) (Column.join s18595 (Column.join s18596 s18597)))))

theorem row1_15_2 : Row true 15 2 :=
  (Column.join (Column.join (Column.join (Column.join s18598 (Column.join s18599 s18600)) (Column.join s18601 (Column.join s18602 s18603))) (Column.join (Column.join s18604 (Column.join s18605 s18606)) (Column.join s18607 (Column.join s18608 s18609)))) (Column.join (Column.join (Column.join s18610 (Column.join s18611 s18612)) (Column.join s18613 (Column.join s18614 s18615))) (Column.join (Column.join s18616 (Column.join s18617 s18618)) (Column.join (Column.join s18619 s18620) (Column.join s18621 s18622)))))

theorem row1_15_3 : Row true 15 3 :=
  (Column.join (Column.join s18623 (Column.join s18624 s18625)) (Column.join s18626 (Column.join s18627 s18628)))

theorem row1_15_4 : Row true 15 4 :=
  (Column.join (Column.join (Column.join (Column.join s18629 (Column.join s18630 s18631)) (Column.join s18632 (Column.join s18633 s18634))) (Column.join (Column.join s18635 (Column.join s18636 s18637)) (Column.join s18638 (Column.join s18639 s18640)))) (Column.join (Column.join (Column.join s18641 (Column.join s18642 s18643)) (Column.join s18644 (Column.join s18645 s18646))) (Column.join (Column.join s18647 (Column.join s18648 s18649)) (Column.join (Column.join s18650 s18651) (Column.join s18652 s18653)))))

theorem row1_15_5 : Row true 15 5 :=
  (Column.join (Column.join (Column.join (Column.join s18654 s18655) (Column.join s18656 (Column.join s18657 s18658))) (Column.join (Column.join s18659 s18660) (Column.join s18661 (Column.join s18662 s18663)))) (Column.join (Column.join (Column.join s18664 s18665) (Column.join s18666 (Column.join s18667 s18668))) (Column.join (Column.join s18669 s18670) (Column.join s18671 (Column.join s18672 s18673)))))

theorem row1_15_6 : Row true 15 6 :=
  (Column.join (Column.join s18674 (Column.join s18675 s18676)) (Column.join s18677 (Column.join s18678 s18679)))

theorem row1_15_7 : Row true 15 7 :=
  (Column.join (Column.join (Column.join (Column.join s18680 (Column.join s18681 s18682)) (Column.join s18683 (Column.join s18684 s18685))) (Column.join (Column.join s18686 (Column.join s18687 s18688)) (Column.join (Column.join s18689 s18690) (Column.join s18691 s18692)))) (Column.join (Column.join (Column.join s18693 (Column.join s18694 s18695)) (Column.join (Column.join s18696 s18697) (Column.join s18698 s18699))) (Column.join (Column.join s18700 (Column.join s18701 s18702)) (Column.join (Column.join s18703 s18704) (Column.join s18705 s18706)))))

theorem vert1_15 : Vertical true 15 16 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_15_0) (Horizontal.one row1_15_1)) (Horizontal.join (Horizontal.one row1_15_2) (Horizontal.one row1_15_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_15_4) (Horizontal.one row1_15_5)) (Horizontal.join (Horizontal.one row1_15_6) (Horizontal.one row1_15_7))))

theorem row1_16_0 : Row true 16 0 :=
  s18707

theorem row1_16_1 : Row true 16 1 :=
  (Column.join (Column.join (Column.join s18708 s18709) (Column.join s18710 s18711)) (Column.join (Column.join s18712 s18713) (Column.join s18714 (Column.join s18715 s18716))))

theorem row1_16_2 : Row true 16 2 :=
  s18717

theorem row1_16_3 : Row true 16 3 :=
  (Column.join (Column.join (Column.join s18718 s18719) (Column.join s18720 (Column.join s18721 s18722))) (Column.join (Column.join s18723 s18724) (Column.join s18725 (Column.join s18726 s18727))))

theorem row1_16_4 : Row true 16 4 :=
  s18728

theorem row1_16_5 : Row true 16 5 :=
  (Column.join (Column.join (Column.join s18729 s18730) (Column.join s18731 s18732)) (Column.join (Column.join s18733 s18734) (Column.join s18735 (Column.join s18736 s18737))))

theorem row1_16_6 : Row true 16 6 :=
  s18738

theorem row1_16_7 : Row true 16 7 :=
  (Column.join (Column.join (Column.join s18739 s18740) (Column.join s18741 (Column.join s18742 s18743))) (Column.join (Column.join s18744 (Column.join s18745 s18746)) (Column.join s18747 (Column.join s18748 s18749))))

theorem row1_16_8 : Row true 16 8 :=
  s18750

theorem vert1_16 : Vertical true 16 17 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_16_0) (Horizontal.one row1_16_1)) (Horizontal.join (Horizontal.one row1_16_2) (Horizontal.one row1_16_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_16_4) (Horizontal.one row1_16_5)) (Horizontal.join (Horizontal.one row1_16_6) (Horizontal.join (Horizontal.one row1_16_7) (Horizontal.one row1_16_8)))))

theorem row1_17_0 : Row true 17 0 :=
  (Column.join (Column.join (Column.join s18751 s18752) (Column.join s18753 (Column.join s18754 s18755))) (Column.join (Column.join s18756 (Column.join s18757 s18758)) (Column.join s18759 (Column.join s18760 s18761))))

theorem row1_17_1 : Row true 17 1 :=
  (Column.join (Column.join (Column.join s18762 (Column.join s18763 s18764)) (Column.join s18765 (Column.join s18766 s18767))) (Column.join (Column.join s18768 (Column.join s18769 s18770)) (Column.join (Column.join s18771 s18772) (Column.join s18773 s18774))))

theorem row1_17_2 : Row true 17 2 :=
  (Column.join (Column.join (Column.join s18775 (Column.join s18776 s18777)) (Column.join (Column.join s18778 s18779) (Column.join s18780 s18781))) (Column.join (Column.join s18782 (Column.join s18783 s18784)) (Column.join (Column.join s18785 s18786) (Column.join s18787 s18788))))

theorem row1_17_3 : Row true 17 3 :=
  (Column.join (Column.join (Column.join s18789 (Column.join s18790 s18791)) (Column.join s18792 (Column.join s18793 s18794))) (Column.join (Column.join s18795 (Column.join s18796 s18797)) (Column.join (Column.join s18798 s18799) (Column.join s18800 s18801))))

theorem row1_17_4 : Row true 17 4 :=
  (Column.join (Column.join (Column.join (Column.join s18802 s18803) (Column.join s18804 s18805)) (Column.join (Column.join s18806 s18807) (Column.join s18808 s18809))) (Column.join (Column.join (Column.join s18810 s18811) (Column.join s18812 s18813)) (Column.join (Column.join s18814 s18815) (Column.join s18816 s18817))))

theorem row1_17_5 : Row true 17 5 :=
  (Column.join (Column.join (Column.join s18818 (Column.join s18819 s18820)) (Column.join (Column.join s18821 s18822) (Column.join s18823 s18824))) (Column.join (Column.join s18825 (Column.join s18826 s18827)) (Column.join (Column.join s18828 s18829) (Column.join s18830 s18831))))

theorem row1_17_6 : Row true 17 6 :=
  (Column.join (Column.join (Column.join s18832 (Column.join s18833 s18834)) (Column.join (Column.join s18835 s18836) (Column.join s18837 s18838))) (Column.join (Column.join s18839 (Column.join s18840 s18841)) (Column.join (Column.join s18842 s18843) (Column.join s18844 s18845))))

theorem row1_17_7 : Row true 17 7 :=
  (Column.join (Column.join (Column.join s18846 (Column.join s18847 s18848)) (Column.join s18849 (Column.join s18850 s18851))) (Column.join (Column.join s18852 (Column.join s18853 s18854)) (Column.join (Column.join s18855 s18856) (Column.join s18857 s18858))))

theorem row1_17_8 : Row true 17 8 :=
  (Column.join (Column.join (Column.join s18859 (Column.join s18860 s18861)) (Column.join (Column.join s18862 s18863) (Column.join s18864 s18865))) (Column.join (Column.join s18866 (Column.join s18867 s18868)) (Column.join (Column.join s18869 s18870) (Column.join s18871 s18872))))

theorem vert1_17 : Vertical true 17 18 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_17_0) (Horizontal.one row1_17_1)) (Horizontal.join (Horizontal.one row1_17_2) (Horizontal.one row1_17_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_17_4) (Horizontal.one row1_17_5)) (Horizontal.join (Horizontal.one row1_17_6) (Horizontal.join (Horizontal.one row1_17_7) (Horizontal.one row1_17_8)))))

theorem row1_18_0 : Row true 18 0 :=
  s18873

theorem row1_18_1 : Row true 18 1 :=
  (Column.join (Column.join (Column.join s18874 s18875) (Column.join s18876 (Column.join s18877 s18878))) (Column.join (Column.join s18879 s18880) (Column.join s18881 (Column.join s18882 s18883))))

theorem row1_18_2 : Row true 18 2 :=
  (Column.join (Column.join (Column.join s18884 s18885) (Column.join s18886 (Column.join s18887 s18888))) (Column.join (Column.join s18889 (Column.join s18890 s18891)) (Column.join s18892 (Column.join s18893 s18894))))

theorem row1_18_3 : Row true 18 3 :=
  s18895

theorem row1_18_4 : Row true 18 4 :=
  (Column.join (Column.join (Column.join s18896 s18897) (Column.join s18898 (Column.join s18899 s18900))) (Column.join (Column.join s18901 (Column.join s18902 s18903)) (Column.join s18904 (Column.join s18905 s18906))))

theorem row1_18_5 : Row true 18 5 :=
  (Column.join (Column.join (Column.join s18907 s18908) (Column.join s18909 (Column.join s18910 s18911))) (Column.join (Column.join s18912 s18913) (Column.join s18914 (Column.join s18915 s18916))))

theorem row1_18_6 : Row true 18 6 :=
  s18917

theorem row1_18_7 : Row true 18 7 :=
  (Column.join (Column.join (Column.join s18918 s18919) (Column.join s18920 (Column.join s18921 s18922))) (Column.join (Column.join s18923 (Column.join s18924 s18925)) (Column.join s18926 (Column.join s18927 s18928))))

theorem row1_18_8 : Row true 18 8 :=
  (Column.join (Column.join (Column.join s18929 (Column.join s18930 s18931)) (Column.join s18932 (Column.join s18933 s18934))) (Column.join (Column.join s18935 (Column.join s18936 s18937)) (Column.join (Column.join s18938 s18939) (Column.join s18940 s18941))))

theorem row1_18_9 : Row true 18 9 :=
  s18942

theorem vert1_18 : Vertical true 18 19 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_18_0) (Horizontal.one row1_18_1)) (Horizontal.join (Horizontal.one row1_18_2) (Horizontal.join (Horizontal.one row1_18_3) (Horizontal.one row1_18_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_18_5) (Horizontal.one row1_18_6)) (Horizontal.join (Horizontal.one row1_18_7) (Horizontal.join (Horizontal.one row1_18_8) (Horizontal.one row1_18_9)))))

theorem row1_19_0 : Row true 19 0 :=
  (Column.join (Column.join (Column.join s18943 s18944) (Column.join s18945 s18946)) (Column.join (Column.join s18947 s18948) (Column.join s18949 s18950)))

theorem row1_19_1 : Row true 19 1 :=
  (Column.join (Column.join (Column.join s18951 s18952) (Column.join s18953 (Column.join s18954 s18955))) (Column.join (Column.join s18956 s18957) (Column.join s18958 (Column.join s18959 s18960))))

theorem row1_19_2 : Row true 19 2 :=
  (Column.join (Column.join (Column.join s18961 s18962) (Column.join s18963 s18964)) (Column.join (Column.join s18965 s18966) (Column.join s18967 (Column.join s18968 s18969))))

theorem row1_19_3 : Row true 19 3 :=
  (Column.join (Column.join (Column.join s18970 s18971) (Column.join s18972 (Column.join s18973 s18974))) (Column.join (Column.join s18975 s18976) (Column.join s18977 (Column.join s18978 s18979))))

theorem row1_19_4 : Row true 19 4 :=
  (Column.join (Column.join (Column.join s18980 s18981) (Column.join s18982 (Column.join s18983 s18984))) (Column.join (Column.join s18985 s18986) (Column.join s18987 (Column.join s18988 s18989))))

theorem row1_19_5 : Row true 19 5 :=
  (Column.join (Column.join (Column.join s18990 s18991) (Column.join s18992 (Column.join s18993 s18994))) (Column.join (Column.join s18995 s18996) (Column.join s18997 (Column.join s18998 s18999))))

theorem row1_19_6 : Row true 19 6 :=
  (Column.join (Column.join (Column.join s19000 s19001) (Column.join s19002 (Column.join s19003 s19004))) (Column.join (Column.join s19005 s19006) (Column.join s19007 (Column.join s19008 s19009))))

theorem row1_19_7 : Row true 19 7 :=
  (Column.join (Column.join (Column.join s19010 s19011) (Column.join s19012 (Column.join s19013 s19014))) (Column.join (Column.join s19015 (Column.join s19016 s19017)) (Column.join s19018 (Column.join s19019 s19020))))

theorem row1_19_8 : Row true 19 8 :=
  (Column.join (Column.join (Column.join s19021 s19022) (Column.join s19023 (Column.join s19024 s19025))) (Column.join (Column.join s19026 (Column.join s19027 s19028)) (Column.join s19029 (Column.join s19030 s19031))))

theorem row1_19_9 : Row true 19 9 :=
  (Column.join (Column.join (Column.join s19032 s19033) (Column.join s19034 (Column.join s19035 s19036))) (Column.join (Column.join s19037 (Column.join s19038 s19039)) (Column.join s19040 (Column.join s19041 s19042))))

theorem vert1_19 : Vertical true 19 20 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_19_0) (Horizontal.one row1_19_1)) (Horizontal.join (Horizontal.one row1_19_2) (Horizontal.join (Horizontal.one row1_19_3) (Horizontal.one row1_19_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_19_5) (Horizontal.one row1_19_6)) (Horizontal.join (Horizontal.one row1_19_7) (Horizontal.join (Horizontal.one row1_19_8) (Horizontal.one row1_19_9)))))

theorem row1_20_0 : Row true 20 0 :=
  s19043

theorem row1_20_1 : Row true 20 1 :=
  (Column.join (Column.join s19044 s19045) (Column.join s19046 (Column.join s19047 s19048)))

theorem row1_20_2 : Row true 20 2 :=
  s19049

theorem row1_20_3 : Row true 20 3 :=
  (Column.join (Column.join s19050 s19051) (Column.join s19052 (Column.join s19053 s19054)))

theorem row1_20_4 : Row true 20 4 :=
  s19055

theorem row1_20_5 : Row true 20 5 :=
  (Column.join (Column.join s19056 s19057) (Column.join s19058 s19059))

theorem row1_20_6 : Row true 20 6 :=
  s19060

theorem row1_20_7 : Row true 20 7 :=
  (Column.join (Column.join s19061 (Column.join s19062 s19063)) (Column.join s19064 (Column.join s19065 s19066)))

theorem row1_20_8 : Row true 20 8 :=
  s19067

theorem row1_20_9 : Row true 20 9 :=
  (Column.join (Column.join s19068 (Column.join s19069 s19070)) (Column.join s19071 (Column.join s19072 s19073)))

theorem row1_20_10 : Row true 20 10 :=
  s19074

theorem vert1_20 : Vertical true 20 21 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_20_0) (Horizontal.one row1_20_1)) (Horizontal.join (Horizontal.one row1_20_2) (Horizontal.join (Horizontal.one row1_20_3) (Horizontal.one row1_20_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_20_5) (Horizontal.join (Horizontal.one row1_20_6) (Horizontal.one row1_20_7))) (Horizontal.join (Horizontal.one row1_20_8) (Horizontal.join (Horizontal.one row1_20_9) (Horizontal.one row1_20_10)))))

theorem row1_21_0 : Row true 21 0 :=
  (Column.join s19075 (Column.join s19076 s19077))

theorem row1_21_1 : Row true 21 1 :=
  (Column.join (Column.join (Column.join s19078 s19079) (Column.join s19080 (Column.join s19081 s19082))) (Column.join (Column.join s19083 s19084) (Column.join s19085 (Column.join s19086 s19087))))

theorem row1_21_2 : Row true 21 2 :=
  (Column.join (Column.join (Column.join s19088 s19089) (Column.join s19090 (Column.join s19091 s19092))) (Column.join (Column.join s19093 s19094) (Column.join s19095 (Column.join s19096 s19097))))

theorem row1_21_3 : Row true 21 3 :=
  (Column.join s19098 (Column.join s19099 s19100))

theorem row1_21_4 : Row true 21 4 :=
  (Column.join (Column.join (Column.join s19101 s19102) (Column.join s19103 (Column.join s19104 s19105))) (Column.join (Column.join s19106 s19107) (Column.join s19108 (Column.join s19109 s19110))))

theorem row1_21_5 : Row true 21 5 :=
  (Column.join (Column.join (Column.join s19111 s19112) (Column.join s19113 (Column.join s19114 s19115))) (Column.join (Column.join s19116 s19117) (Column.join s19118 (Column.join s19119 s19120))))

theorem row1_21_6 : Row true 21 6 :=
  (Column.join s19121 (Column.join s19122 s19123))

theorem row1_21_7 : Row true 21 7 :=
  (Column.join (Column.join (Column.join s19124 s19125) (Column.join s19126 (Column.join s19127 s19128))) (Column.join (Column.join s19129 (Column.join s19130 s19131)) (Column.join s19132 (Column.join s19133 s19134))))

theorem row1_21_8 : Row true 21 8 :=
  (Column.join (Column.join (Column.join s19135 (Column.join s19136 s19137)) (Column.join s19138 (Column.join s19139 s19140))) (Column.join (Column.join s19141 (Column.join s19142 s19143)) (Column.join s19144 (Column.join s19145 s19146))))

theorem row1_21_9 : Row true 21 9 :=
  (Column.join s19147 (Column.join s19148 s19149))

theorem row1_21_10 : Row true 21 10 :=
  (Column.join (Column.join (Column.join s19150 (Column.join s19151 s19152)) (Column.join s19153 (Column.join s19154 s19155))) (Column.join (Column.join s19156 (Column.join s19157 s19158)) (Column.join s19159 (Column.join s19160 s19161))))

theorem vert1_21 : Vertical true 21 22 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_21_0) (Horizontal.one row1_21_1)) (Horizontal.join (Horizontal.one row1_21_2) (Horizontal.join (Horizontal.one row1_21_3) (Horizontal.one row1_21_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_21_5) (Horizontal.join (Horizontal.one row1_21_6) (Horizontal.one row1_21_7))) (Horizontal.join (Horizontal.one row1_21_8) (Horizontal.join (Horizontal.one row1_21_9) (Horizontal.one row1_21_10)))))

theorem row1_22_0 : Row true 22 0 :=
  (Column.join (Column.join s19162 s19163) (Column.join s19164 s19165))

theorem row1_22_1 : Row true 22 1 :=
  (Column.join (Column.join s19166 s19167) (Column.join s19168 s19169))

theorem row1_22_2 : Row true 22 2 :=
  (Column.join (Column.join s19170 s19171) (Column.join s19172 s19173))

theorem row1_22_3 : Row true 22 3 :=
  (Column.join (Column.join s19174 s19175) (Column.join s19176 s19177))

theorem row1_22_4 : Row true 22 4 :=
  (Column.join (Column.join s19178 s19179) (Column.join s19180 s19181))

theorem row1_22_5 : Row true 22 5 :=
  (Column.join (Column.join s19182 s19183) (Column.join s19184 s19185))

theorem row1_22_6 : Row true 22 6 :=
  (Column.join (Column.join s19186 s19187) (Column.join s19188 (Column.join s19189 s19190)))

theorem row1_22_7 : Row true 22 7 :=
  (Column.join (Column.join s19191 s19192) (Column.join s19193 (Column.join s19194 s19195)))

theorem row1_22_8 : Row true 22 8 :=
  (Column.join (Column.join s19196 s19197) (Column.join s19198 (Column.join s19199 s19200)))

theorem row1_22_9 : Row true 22 9 :=
  (Column.join (Column.join s19201 s19202) (Column.join s19203 (Column.join s19204 s19205)))

theorem row1_22_10 : Row true 22 10 :=
  (Column.join (Column.join s19206 (Column.join s19207 s19208)) (Column.join s19209 (Column.join s19210 s19211)))

theorem row1_22_11 : Row true 22 11 :=
  (Column.join (Column.join s19212 (Column.join s19213 s19214)) (Column.join s19215 (Column.join s19216 s19217)))

theorem vert1_22 : Vertical true 22 23 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_22_0) (Horizontal.join (Horizontal.one row1_22_1) (Horizontal.one row1_22_2))) (Horizontal.join (Horizontal.one row1_22_3) (Horizontal.join (Horizontal.one row1_22_4) (Horizontal.one row1_22_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_22_6) (Horizontal.join (Horizontal.one row1_22_7) (Horizontal.one row1_22_8))) (Horizontal.join (Horizontal.one row1_22_9) (Horizontal.join (Horizontal.one row1_22_10) (Horizontal.one row1_22_11)))))

theorem row1_23_0 : Row true 23 0 :=
  (Column.join (Column.join s19218 s19219) (Column.join s19220 (Column.join s19221 s19222)))

theorem row1_23_1 : Row true 23 1 :=
  (Column.join (Column.join s19223 s19224) (Column.join s19225 (Column.join s19226 s19227)))

theorem row1_23_2 : Row true 23 2 :=
  (Column.join (Column.join s19228 s19229) (Column.join s19230 (Column.join s19231 s19232)))

theorem row1_23_3 : Row true 23 3 :=
  (Column.join (Column.join s19233 (Column.join s19234 s19235)) (Column.join s19236 (Column.join s19237 s19238)))

theorem row1_23_4 : Row true 23 4 :=
  (Column.join (Column.join s19239 s19240) (Column.join s19241 (Column.join s19242 s19243)))

theorem row1_23_5 : Row true 23 5 :=
  (Column.join (Column.join s19244 (Column.join s19245 s19246)) (Column.join s19247 (Column.join s19248 s19249)))

theorem row1_23_6 : Row true 23 6 :=
  (Column.join (Column.join s19250 (Column.join s19251 s19252)) (Column.join s19253 (Column.join s19254 s19255)))

theorem row1_23_7 : Row true 23 7 :=
  (Column.join (Column.join s19256 (Column.join s19257 s19258)) (Column.join s19259 (Column.join s19260 s19261)))

theorem row1_23_8 : Row true 23 8 :=
  (Column.join (Column.join s19262 (Column.join s19263 s19264)) (Column.join s19265 (Column.join s19266 s19267)))

theorem row1_23_9 : Row true 23 9 :=
  (Column.join (Column.join s19268 (Column.join s19269 s19270)) (Column.join (Column.join s19271 s19272) (Column.join s19273 s19274)))

theorem row1_23_10 : Row true 23 10 :=
  (Column.join (Column.join s19275 (Column.join s19276 s19277)) (Column.join (Column.join s19278 s19279) (Column.join s19280 s19281)))

theorem row1_23_11 : Row true 23 11 :=
  (Column.join (Column.join (Column.join s19282 s19283) (Column.join s19284 s19285)) (Column.join (Column.join s19286 s19287) (Column.join s19288 s19289)))

theorem vert1_23 : Vertical true 23 24 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_23_0) (Horizontal.join (Horizontal.one row1_23_1) (Horizontal.one row1_23_2))) (Horizontal.join (Horizontal.one row1_23_3) (Horizontal.join (Horizontal.one row1_23_4) (Horizontal.one row1_23_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_23_6) (Horizontal.join (Horizontal.one row1_23_7) (Horizontal.one row1_23_8))) (Horizontal.join (Horizontal.one row1_23_9) (Horizontal.join (Horizontal.one row1_23_10) (Horizontal.one row1_23_11)))))

theorem row1_24_0 : Row true 24 0 :=
  s19290

theorem row1_24_1 : Row true 24 1 :=
  (Column.join (Column.join s19291 s19292) (Column.join s19293 s19294))

theorem row1_24_2 : Row true 24 2 :=
  s19295

theorem row1_24_3 : Row true 24 3 :=
  (Column.join s19296 s19297)

theorem row1_24_4 : Row true 24 4 :=
  s19298

theorem row1_24_5 : Row true 24 5 :=
  (Column.join (Column.join s19299 s19300) (Column.join s19301 (Column.join s19302 s19303)))

theorem row1_24_6 : Row true 24 6 :=
  s19304

theorem row1_24_7 : Row true 24 7 :=
  (Column.join (Column.join s19305 s19306) (Column.join s19307 (Column.join s19308 s19309)))

theorem row1_24_8 : Row true 24 8 :=
  s19310

theorem row1_24_9 : Row true 24 9 :=
  (Column.join s19311 s19312)

theorem row1_24_10 : Row true 24 10 :=
  s19313

theorem row1_24_11 : Row true 24 11 :=
  (Column.join (Column.join s19314 (Column.join s19315 s19316)) (Column.join s19317 (Column.join s19318 s19319)))

theorem row1_24_12 : Row true 24 12 :=
  s19320

theorem vert1_24 : Vertical true 24 25 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_24_0) (Horizontal.join (Horizontal.one row1_24_1) (Horizontal.one row1_24_2))) (Horizontal.join (Horizontal.one row1_24_3) (Horizontal.join (Horizontal.one row1_24_4) (Horizontal.one row1_24_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_24_6) (Horizontal.join (Horizontal.one row1_24_7) (Horizontal.one row1_24_8))) (Horizontal.join (Horizontal.join (Horizontal.one row1_24_9) (Horizontal.one row1_24_10)) (Horizontal.join (Horizontal.one row1_24_11) (Horizontal.one row1_24_12)))))

theorem row1_25_0 : Row true 25 0 :=
  s19321

theorem row1_25_1 : Row true 25 1 :=
  (Column.join (Column.join s19322 s19323) (Column.join s19324 s19325))

theorem row1_25_2 : Row true 25 2 :=
  (Column.join (Column.join s19326 s19327) (Column.join s19328 (Column.join s19329 s19330)))

theorem row1_25_3 : Row true 25 3 :=
  (Column.join (Column.join s19331 s19332) (Column.join s19333 s19334))

theorem row1_25_4 : Row true 25 4 :=
  (Column.join (Column.join s19335 s19336) (Column.join s19337 (Column.join s19338 s19339)))

theorem row1_25_5 : Row true 25 5 :=
  s19340

theorem row1_25_6 : Row true 25 6 :=
  (Column.join (Column.join s19341 s19342) (Column.join s19343 (Column.join s19344 s19345)))

theorem row1_25_7 : Row true 25 7 :=
  (Column.join (Column.join s19346 s19347) (Column.join s19348 (Column.join s19349 s19350)))

theorem row1_25_8 : Row true 25 8 :=
  (Column.join (Column.join s19351 s19352) (Column.join s19353 (Column.join s19354 s19355)))

theorem row1_25_9 : Row true 25 9 :=
  (Column.join (Column.join s19356 s19357) (Column.join s19358 (Column.join s19359 s19360)))

theorem row1_25_10 : Row true 25 10 :=
  s19361

theorem row1_25_11 : Row true 25 11 :=
  (Column.join (Column.join s19362 s19363) (Column.join s19364 (Column.join s19365 s19366)))

theorem row1_25_12 : Row true 25 12 :=
  (Column.join (Column.join s19367 (Column.join s19368 s19369)) (Column.join s19370 (Column.join s19371 s19372)))

theorem vert1_25 : Vertical true 25 26 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_25_0) (Horizontal.join (Horizontal.one row1_25_1) (Horizontal.one row1_25_2))) (Horizontal.join (Horizontal.one row1_25_3) (Horizontal.join (Horizontal.one row1_25_4) (Horizontal.one row1_25_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_25_6) (Horizontal.join (Horizontal.one row1_25_7) (Horizontal.one row1_25_8))) (Horizontal.join (Horizontal.join (Horizontal.one row1_25_9) (Horizontal.one row1_25_10)) (Horizontal.join (Horizontal.one row1_25_11) (Horizontal.one row1_25_12)))))

end BealWork.Packed
