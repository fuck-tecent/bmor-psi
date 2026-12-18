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

theorem row1_26_0 : Row true 26 0 :=
  (Column.join s19373 (Column.join s19374 s19375))

theorem row1_26_1 : Row true 26 1 :=
  (Column.join s19376 (Column.join s19377 s19378))

theorem row1_26_2 : Row true 26 2 :=
  (Column.join s19379 (Column.join s19380 s19381))

theorem row1_26_3 : Row true 26 3 :=
  (Column.join s19382 s19383)

theorem row1_26_4 : Row true 26 4 :=
  (Column.join s19384 (Column.join s19385 s19386))

theorem row1_26_5 : Row true 26 5 :=
  (Column.join s19387 (Column.join s19388 s19389))

theorem row1_26_6 : Row true 26 6 :=
  (Column.join s19390 (Column.join s19391 s19392))

theorem row1_26_7 : Row true 26 7 :=
  (Column.join s19393 (Column.join s19394 s19395))

theorem row1_26_8 : Row true 26 8 :=
  (Column.join s19396 (Column.join s19397 s19398))

theorem row1_26_9 : Row true 26 9 :=
  (Column.join s19399 (Column.join s19400 s19401))

theorem row1_26_10 : Row true 26 10 :=
  (Column.join (Column.join s19402 s19403) (Column.join s19404 s19405))

theorem row1_26_11 : Row true 26 11 :=
  (Column.join s19406 (Column.join s19407 s19408))

theorem row1_26_12 : Row true 26 12 :=
  (Column.join (Column.join s19409 s19410) (Column.join s19411 s19412))

theorem row1_26_13 : Row true 26 13 :=
  (Column.join s19413 (Column.join s19414 s19415))

theorem vert1_26 : Vertical true 26 27 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_26_0) (Horizontal.join (Horizontal.one row1_26_1) (Horizontal.one row1_26_2))) (Horizontal.join (Horizontal.join (Horizontal.one row1_26_3) (Horizontal.one row1_26_4)) (Horizontal.join (Horizontal.one row1_26_5) (Horizontal.one row1_26_6)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_26_7) (Horizontal.join (Horizontal.one row1_26_8) (Horizontal.one row1_26_9))) (Horizontal.join (Horizontal.join (Horizontal.one row1_26_10) (Horizontal.one row1_26_11)) (Horizontal.join (Horizontal.one row1_26_12) (Horizontal.one row1_26_13)))))

theorem row1_27_0 : Row true 27 0 :=
  s19416

theorem row1_27_1 : Row true 27 1 :=
  (Column.join (Column.join s19417 s19418) (Column.join s19419 (Column.join s19420 s19421)))

theorem row1_27_2 : Row true 27 2 :=
  (Column.join (Column.join s19422 s19423) (Column.join s19424 s19425))

theorem row1_27_3 : Row true 27 3 :=
  s19426

theorem row1_27_4 : Row true 27 4 :=
  (Column.join (Column.join s19427 s19428) (Column.join s19429 (Column.join s19430 s19431)))

theorem row1_27_5 : Row true 27 5 :=
  (Column.join (Column.join s19432 s19433) (Column.join s19434 (Column.join s19435 s19436)))

theorem row1_27_6 : Row true 27 6 :=
  s19437

theorem row1_27_7 : Row true 27 7 :=
  (Column.join (Column.join s19438 s19439) (Column.join s19440 (Column.join s19441 s19442)))

theorem row1_27_8 : Row true 27 8 :=
  (Column.join (Column.join s19443 s19444) (Column.join s19445 (Column.join s19446 s19447)))

theorem row1_27_9 : Row true 27 9 :=
  s19448

theorem row1_27_10 : Row true 27 10 :=
  (Column.join (Column.join s19449 s19450) (Column.join s19451 (Column.join s19452 s19453)))

theorem row1_27_11 : Row true 27 11 :=
  (Column.join (Column.join s19454 (Column.join s19455 s19456)) (Column.join s19457 (Column.join s19458 s19459)))

theorem row1_27_12 : Row true 27 12 :=
  s19460

theorem row1_27_13 : Row true 27 13 :=
  (Column.join (Column.join s19461 (Column.join s19462 s19463)) (Column.join s19464 (Column.join s19465 s19466)))

theorem vert1_27 : Vertical true 27 28 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_27_0) (Horizontal.join (Horizontal.one row1_27_1) (Horizontal.one row1_27_2))) (Horizontal.join (Horizontal.join (Horizontal.one row1_27_3) (Horizontal.one row1_27_4)) (Horizontal.join (Horizontal.one row1_27_5) (Horizontal.one row1_27_6)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_27_7) (Horizontal.join (Horizontal.one row1_27_8) (Horizontal.one row1_27_9))) (Horizontal.join (Horizontal.join (Horizontal.one row1_27_10) (Horizontal.one row1_27_11)) (Horizontal.join (Horizontal.one row1_27_12) (Horizontal.one row1_27_13)))))

theorem row1_28_0 : Row true 28 0 :=
  s19467

theorem row1_28_1 : Row true 28 1 :=
  (Column.join s19468 s19469)

theorem row1_28_2 : Row true 28 2 :=
  s19470

theorem row1_28_3 : Row true 28 3 :=
  (Column.join s19471 s19472)

theorem row1_28_4 : Row true 28 4 :=
  s19473

theorem row1_28_5 : Row true 28 5 :=
  (Column.join s19474 s19475)

theorem row1_28_6 : Row true 28 6 :=
  s19476

theorem row1_28_7 : Row true 28 7 :=
  (Column.join s19477 s19478)

theorem row1_28_8 : Row true 28 8 :=
  s19479

theorem row1_28_9 : Row true 28 9 :=
  (Column.join s19480 (Column.join s19481 s19482))

theorem row1_28_10 : Row true 28 10 :=
  s19483

theorem row1_28_11 : Row true 28 11 :=
  (Column.join s19484 s19485)

theorem row1_28_12 : Row true 28 12 :=
  s19486

theorem row1_28_13 : Row true 28 13 :=
  (Column.join s19487 (Column.join s19488 s19489))

theorem row1_28_14 : Row true 28 14 :=
  s19490

theorem vert1_28 : Vertical true 28 29 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_28_0) (Horizontal.join (Horizontal.one row1_28_1) (Horizontal.one row1_28_2))) (Horizontal.join (Horizontal.join (Horizontal.one row1_28_3) (Horizontal.one row1_28_4)) (Horizontal.join (Horizontal.one row1_28_5) (Horizontal.one row1_28_6)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_28_7) (Horizontal.one row1_28_8)) (Horizontal.join (Horizontal.one row1_28_9) (Horizontal.one row1_28_10))) (Horizontal.join (Horizontal.join (Horizontal.one row1_28_11) (Horizontal.one row1_28_12)) (Horizontal.join (Horizontal.one row1_28_13) (Horizontal.one row1_28_14)))))

theorem row1_29_0 : Row true 29 0 :=
  (Column.join s19491 s19492)

theorem row1_29_1 : Row true 29 1 :=
  (Column.join s19493 (Column.join s19494 s19495))

theorem row1_29_2 : Row true 29 2 :=
  (Column.join s19496 (Column.join s19497 s19498))

theorem row1_29_3 : Row true 29 3 :=
  (Column.join s19499 (Column.join s19500 s19501))

theorem row1_29_4 : Row true 29 4 :=
  (Column.join s19502 (Column.join s19503 s19504))

theorem row1_29_5 : Row true 29 5 :=
  (Column.join s19505 s19506)

theorem row1_29_6 : Row true 29 6 :=
  (Column.join s19507 (Column.join s19508 s19509))

theorem row1_29_7 : Row true 29 7 :=
  (Column.join s19510 (Column.join s19511 s19512))

theorem row1_29_8 : Row true 29 8 :=
  (Column.join s19513 (Column.join s19514 s19515))

theorem row1_29_9 : Row true 29 9 :=
  (Column.join s19516 (Column.join s19517 s19518))

theorem row1_29_10 : Row true 29 10 :=
  (Column.join (Column.join s19519 s19520) (Column.join s19521 s19522))

theorem row1_29_11 : Row true 29 11 :=
  (Column.join s19523 (Column.join s19524 s19525))

theorem row1_29_12 : Row true 29 12 :=
  (Column.join (Column.join s19526 s19527) (Column.join s19528 s19529))

theorem row1_29_13 : Row true 29 13 :=
  (Column.join s19530 (Column.join s19531 s19532))

theorem row1_29_14 : Row true 29 14 :=
  (Column.join (Column.join s19533 s19534) (Column.join s19535 s19536))

theorem vert1_29 : Vertical true 29 30 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_29_0) (Horizontal.join (Horizontal.one row1_29_1) (Horizontal.one row1_29_2))) (Horizontal.join (Horizontal.join (Horizontal.one row1_29_3) (Horizontal.one row1_29_4)) (Horizontal.join (Horizontal.one row1_29_5) (Horizontal.one row1_29_6)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_29_7) (Horizontal.one row1_29_8)) (Horizontal.join (Horizontal.one row1_29_9) (Horizontal.one row1_29_10))) (Horizontal.join (Horizontal.join (Horizontal.one row1_29_11) (Horizontal.one row1_29_12)) (Horizontal.join (Horizontal.one row1_29_13) (Horizontal.one row1_29_14)))))

theorem row1_30_0 : Row true 30 0 :=
  s19537

theorem row1_30_1 : Row true 30 1 :=
  (Column.join s19538 s19539)

theorem row1_30_2 : Row true 30 2 :=
  (Column.join s19540 (Column.join s19541 s19542))

theorem row1_30_3 : Row true 30 3 :=
  s19543

theorem row1_30_4 : Row true 30 4 :=
  (Column.join s19544 s19545)

theorem row1_30_5 : Row true 30 5 :=
  (Column.join s19546 s19547)

theorem row1_30_6 : Row true 30 6 :=
  s19548

theorem row1_30_7 : Row true 30 7 :=
  (Column.join s19549 s19550)

theorem row1_30_8 : Row true 30 8 :=
  (Column.join s19551 (Column.join s19552 s19553))

theorem row1_30_9 : Row true 30 9 :=
  s19554

theorem row1_30_10 : Row true 30 10 :=
  (Column.join s19555 s19556)

theorem row1_30_11 : Row true 30 11 :=
  (Column.join s19557 (Column.join s19558 s19559))

theorem row1_30_12 : Row true 30 12 :=
  s19560

theorem row1_30_13 : Row true 30 13 :=
  (Column.join s19561 (Column.join s19562 s19563))

theorem row1_30_14 : Row true 30 14 :=
  (Column.join s19564 (Column.join s19565 s19566))

theorem row1_30_15 : Row true 30 15 :=
  s19567

theorem vert1_30 : Vertical true 30 31 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_30_0) (Horizontal.one row1_30_1)) (Horizontal.join (Horizontal.one row1_30_2) (Horizontal.one row1_30_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_30_4) (Horizontal.one row1_30_5)) (Horizontal.join (Horizontal.one row1_30_6) (Horizontal.one row1_30_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_30_8) (Horizontal.one row1_30_9)) (Horizontal.join (Horizontal.one row1_30_10) (Horizontal.one row1_30_11))) (Horizontal.join (Horizontal.join (Horizontal.one row1_30_12) (Horizontal.one row1_30_13)) (Horizontal.join (Horizontal.one row1_30_14) (Horizontal.one row1_30_15)))))

theorem row1_31_0 : Row true 31 0 :=
  (Column.join s19568 s19569)

theorem row1_31_1 : Row true 31 1 :=
  (Column.join s19570 s19571)

theorem row1_31_2 : Row true 31 2 :=
  (Column.join s19572 s19573)

theorem row1_31_3 : Row true 31 3 :=
  (Column.join s19574 s19575)

theorem row1_31_4 : Row true 31 4 :=
  (Column.join s19576 s19577)

theorem row1_31_5 : Row true 31 5 :=
  (Column.join s19578 s19579)

theorem row1_31_6 : Row true 31 6 :=
  (Column.join s19580 s19581)

theorem row1_31_7 : Row true 31 7 :=
  (Column.join s19582 s19583)

theorem row1_31_8 : Row true 31 8 :=
  (Column.join s19584 s19585)

theorem row1_31_9 : Row true 31 9 :=
  (Column.join s19586 s19587)

theorem row1_31_10 : Row true 31 10 :=
  (Column.join s19588 s19589)

theorem row1_31_11 : Row true 31 11 :=
  (Column.join s19590 s19591)

theorem row1_31_12 : Row true 31 12 :=
  (Column.join s19592 (Column.join s19593 s19594))

theorem row1_31_13 : Row true 31 13 :=
  (Column.join s19595 (Column.join s19596 s19597))

theorem row1_31_14 : Row true 31 14 :=
  (Column.join s19598 (Column.join s19599 s19600))

theorem row1_31_15 : Row true 31 15 :=
  (Column.join s19601 (Column.join s19602 s19603))

theorem vert1_31 : Vertical true 31 32 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_31_0) (Horizontal.one row1_31_1)) (Horizontal.join (Horizontal.one row1_31_2) (Horizontal.one row1_31_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_31_4) (Horizontal.one row1_31_5)) (Horizontal.join (Horizontal.one row1_31_6) (Horizontal.one row1_31_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_31_8) (Horizontal.one row1_31_9)) (Horizontal.join (Horizontal.one row1_31_10) (Horizontal.one row1_31_11))) (Horizontal.join (Horizontal.join (Horizontal.one row1_31_12) (Horizontal.one row1_31_13)) (Horizontal.join (Horizontal.one row1_31_14) (Horizontal.one row1_31_15)))))

theorem row1_32_0 : Row true 32 0 :=
  s19604

theorem row1_32_1 : Row true 32 1 :=
  s19605

theorem row1_32_2 : Row true 32 2 :=
  s19606

theorem row1_32_3 : Row true 32 3 :=
  s19607

theorem row1_32_4 : Row true 32 4 :=
  s19608

theorem row1_32_5 : Row true 32 5 :=
  s19609

theorem row1_32_6 : Row true 32 6 :=
  s19610

theorem row1_32_7 : Row true 32 7 :=
  s19611

theorem row1_32_8 : Row true 32 8 :=
  s19612

theorem row1_32_9 : Row true 32 9 :=
  s19613

theorem row1_32_10 : Row true 32 10 :=
  s19614

theorem row1_32_11 : Row true 32 11 :=
  s19615

theorem row1_32_12 : Row true 32 12 :=
  s19616

theorem row1_32_13 : Row true 32 13 :=
  (Column.join s19617 s19618)

theorem row1_32_14 : Row true 32 14 :=
  s19619

theorem row1_32_15 : Row true 32 15 :=
  (Column.join s19620 s19621)

theorem row1_32_16 : Row true 32 16 :=
  s19622

theorem vert1_32 : Vertical true 32 33 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_32_0) (Horizontal.one row1_32_1)) (Horizontal.join (Horizontal.one row1_32_2) (Horizontal.one row1_32_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_32_4) (Horizontal.one row1_32_5)) (Horizontal.join (Horizontal.one row1_32_6) (Horizontal.one row1_32_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_32_8) (Horizontal.one row1_32_9)) (Horizontal.join (Horizontal.one row1_32_10) (Horizontal.one row1_32_11))) (Horizontal.join (Horizontal.join (Horizontal.one row1_32_12) (Horizontal.one row1_32_13)) (Horizontal.join (Horizontal.one row1_32_14) (Horizontal.join (Horizontal.one row1_32_15) (Horizontal.one row1_32_16))))))

theorem row1_33_0 : Row true 33 0 :=
  s19623

theorem row1_33_1 : Row true 33 1 :=
  (Column.join s19624 s19625)

theorem row1_33_2 : Row true 33 2 :=
  (Column.join s19626 s19627)

theorem row1_33_3 : Row true 33 3 :=
  s19628

theorem row1_33_4 : Row true 33 4 :=
  (Column.join s19629 s19630)

theorem row1_33_5 : Row true 33 5 :=
  (Column.join s19631 s19632)

theorem row1_33_6 : Row true 33 6 :=
  s19633

theorem row1_33_7 : Row true 33 7 :=
  (Column.join s19634 s19635)

theorem row1_33_8 : Row true 33 8 :=
  (Column.join s19636 s19637)

theorem row1_33_9 : Row true 33 9 :=
  s19638

theorem row1_33_10 : Row true 33 10 :=
  (Column.join s19639 (Column.join s19640 s19641))

theorem row1_33_11 : Row true 33 11 :=
  (Column.join s19642 (Column.join s19643 s19644))

theorem row1_33_12 : Row true 33 12 :=
  s19645

theorem row1_33_13 : Row true 33 13 :=
  (Column.join s19646 (Column.join s19647 s19648))

theorem row1_33_14 : Row true 33 14 :=
  (Column.join s19649 (Column.join s19650 s19651))

theorem row1_33_15 : Row true 33 15 :=
  s19652

theorem row1_33_16 : Row true 33 16 :=
  (Column.join s19653 (Column.join s19654 s19655))

theorem vert1_33 : Vertical true 33 34 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_33_0) (Horizontal.one row1_33_1)) (Horizontal.join (Horizontal.one row1_33_2) (Horizontal.one row1_33_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_33_4) (Horizontal.one row1_33_5)) (Horizontal.join (Horizontal.one row1_33_6) (Horizontal.one row1_33_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_33_8) (Horizontal.one row1_33_9)) (Horizontal.join (Horizontal.one row1_33_10) (Horizontal.one row1_33_11))) (Horizontal.join (Horizontal.join (Horizontal.one row1_33_12) (Horizontal.one row1_33_13)) (Horizontal.join (Horizontal.one row1_33_14) (Horizontal.join (Horizontal.one row1_33_15) (Horizontal.one row1_33_16))))))

theorem row1_34_0 : Row true 34 0 :=
  s19656

theorem row1_34_1 : Row true 34 1 :=
  s19657

theorem row1_34_2 : Row true 34 2 :=
  s19658

theorem row1_34_3 : Row true 34 3 :=
  s19659

theorem row1_34_4 : Row true 34 4 :=
  s19660

theorem row1_34_5 : Row true 34 5 :=
  s19661

theorem row1_34_6 : Row true 34 6 :=
  s19662

theorem row1_34_7 : Row true 34 7 :=
  s19663

theorem row1_34_8 : Row true 34 8 :=
  s19664

theorem row1_34_9 : Row true 34 9 :=
  s19665

theorem row1_34_10 : Row true 34 10 :=
  s19666

theorem row1_34_11 : Row true 34 11 :=
  s19667

theorem row1_34_12 : Row true 34 12 :=
  s19668

theorem row1_34_13 : Row true 34 13 :=
  s19669

theorem row1_34_14 : Row true 34 14 :=
  s19670

theorem row1_34_15 : Row true 34 15 :=
  s19671

theorem row1_34_16 : Row true 34 16 :=
  s19672

theorem row1_34_17 : Row true 34 17 :=
  (Column.join s19673 s19674)

theorem vert1_34 : Vertical true 34 35 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_34_0) (Horizontal.one row1_34_1)) (Horizontal.join (Horizontal.one row1_34_2) (Horizontal.one row1_34_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_34_4) (Horizontal.one row1_34_5)) (Horizontal.join (Horizontal.one row1_34_6) (Horizontal.join (Horizontal.one row1_34_7) (Horizontal.one row1_34_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_34_9) (Horizontal.one row1_34_10)) (Horizontal.join (Horizontal.one row1_34_11) (Horizontal.one row1_34_12))) (Horizontal.join (Horizontal.join (Horizontal.one row1_34_13) (Horizontal.one row1_34_14)) (Horizontal.join (Horizontal.one row1_34_15) (Horizontal.join (Horizontal.one row1_34_16) (Horizontal.one row1_34_17))))))

theorem row1_35_0 : Row true 35 0 :=
  s19675

theorem row1_35_1 : Row true 35 1 :=
  s19676

theorem row1_35_2 : Row true 35 2 :=
  s19677

theorem row1_35_3 : Row true 35 3 :=
  s19678

theorem row1_35_4 : Row true 35 4 :=
  s19679

theorem row1_35_5 : Row true 35 5 :=
  s19680

theorem row1_35_6 : Row true 35 6 :=
  s19681

theorem row1_35_7 : Row true 35 7 :=
  s19682

theorem row1_35_8 : Row true 35 8 :=
  s19683

theorem row1_35_9 : Row true 35 9 :=
  s19684

theorem row1_35_10 : Row true 35 10 :=
  s19685

theorem row1_35_11 : Row true 35 11 :=
  s19686

theorem row1_35_12 : Row true 35 12 :=
  (Column.join s19687 s19688)

theorem row1_35_13 : Row true 35 13 :=
  (Column.join s19689 s19690)

theorem row1_35_14 : Row true 35 14 :=
  s19691

theorem row1_35_15 : Row true 35 15 :=
  s19692

theorem row1_35_16 : Row true 35 16 :=
  (Column.join s19693 s19694)

theorem row1_35_17 : Row true 35 17 :=
  (Column.join s19695 s19696)

theorem vert1_35 : Vertical true 35 36 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_35_0) (Horizontal.one row1_35_1)) (Horizontal.join (Horizontal.one row1_35_2) (Horizontal.one row1_35_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_35_4) (Horizontal.one row1_35_5)) (Horizontal.join (Horizontal.one row1_35_6) (Horizontal.join (Horizontal.one row1_35_7) (Horizontal.one row1_35_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_35_9) (Horizontal.one row1_35_10)) (Horizontal.join (Horizontal.one row1_35_11) (Horizontal.one row1_35_12))) (Horizontal.join (Horizontal.join (Horizontal.one row1_35_13) (Horizontal.one row1_35_14)) (Horizontal.join (Horizontal.one row1_35_15) (Horizontal.join (Horizontal.one row1_35_16) (Horizontal.one row1_35_17))))))

theorem row1_36_0 : Row true 36 0 :=
  s19697

theorem row1_36_1 : Row true 36 1 :=
  s19698

theorem row1_36_2 : Row true 36 2 :=
  s19699

theorem row1_36_3 : Row true 36 3 :=
  s19700

theorem row1_36_4 : Row true 36 4 :=
  s19701

theorem row1_36_5 : Row true 36 5 :=
  s19702

theorem row1_36_6 : Row true 36 6 :=
  s19703

theorem row1_36_7 : Row true 36 7 :=
  s19704

theorem row1_36_8 : Row true 36 8 :=
  s19705

theorem row1_36_9 : Row true 36 9 :=
  s19706

theorem row1_36_10 : Row true 36 10 :=
  s19707

theorem row1_36_11 : Row true 36 11 :=
  s19708

theorem row1_36_12 : Row true 36 12 :=
  s19709

theorem row1_36_13 : Row true 36 13 :=
  s19710

theorem row1_36_14 : Row true 36 14 :=
  s19711

theorem row1_36_15 : Row true 36 15 :=
  s19712

theorem row1_36_16 : Row true 36 16 :=
  s19713

theorem row1_36_17 : Row true 36 17 :=
  s19714

theorem row1_36_18 : Row true 36 18 :=
  s19715

theorem vert1_36 : Vertical true 36 37 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_36_0) (Horizontal.one row1_36_1)) (Horizontal.join (Horizontal.one row1_36_2) (Horizontal.one row1_36_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_36_4) (Horizontal.one row1_36_5)) (Horizontal.join (Horizontal.one row1_36_6) (Horizontal.join (Horizontal.one row1_36_7) (Horizontal.one row1_36_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_36_9) (Horizontal.one row1_36_10)) (Horizontal.join (Horizontal.one row1_36_11) (Horizontal.join (Horizontal.one row1_36_12) (Horizontal.one row1_36_13)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_36_14) (Horizontal.one row1_36_15)) (Horizontal.join (Horizontal.one row1_36_16) (Horizontal.join (Horizontal.one row1_36_17) (Horizontal.one row1_36_18))))))

theorem row1_37_0 : Row true 37 0 :=
  s19716

theorem row1_37_1 : Row true 37 1 :=
  s19717

theorem row1_37_2 : Row true 37 2 :=
  s19718

theorem row1_37_3 : Row true 37 3 :=
  s19719

theorem row1_37_4 : Row true 37 4 :=
  s19720

theorem row1_37_5 : Row true 37 5 :=
  s19721

theorem row1_37_6 : Row true 37 6 :=
  s19722

theorem row1_37_7 : Row true 37 7 :=
  s19723

theorem row1_37_8 : Row true 37 8 :=
  s19724

theorem row1_37_9 : Row true 37 9 :=
  s19725

theorem row1_37_10 : Row true 37 10 :=
  s19726

theorem row1_37_11 : Row true 37 11 :=
  s19727

theorem row1_37_12 : Row true 37 12 :=
  s19728

theorem row1_37_13 : Row true 37 13 :=
  s19729

theorem row1_37_14 : Row true 37 14 :=
  s19730

theorem row1_37_15 : Row true 37 15 :=
  s19731

theorem row1_37_16 : Row true 37 16 :=
  s19732

theorem row1_37_17 : Row true 37 17 :=
  s19733

theorem row1_37_18 : Row true 37 18 :=
  (Column.join s19734 s19735)

theorem vert1_37 : Vertical true 37 38 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_37_0) (Horizontal.one row1_37_1)) (Horizontal.join (Horizontal.one row1_37_2) (Horizontal.one row1_37_3))) (Horizontal.join (Horizontal.join (Horizontal.one row1_37_4) (Horizontal.one row1_37_5)) (Horizontal.join (Horizontal.one row1_37_6) (Horizontal.join (Horizontal.one row1_37_7) (Horizontal.one row1_37_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_37_9) (Horizontal.one row1_37_10)) (Horizontal.join (Horizontal.one row1_37_11) (Horizontal.join (Horizontal.one row1_37_12) (Horizontal.one row1_37_13)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_37_14) (Horizontal.one row1_37_15)) (Horizontal.join (Horizontal.one row1_37_16) (Horizontal.join (Horizontal.one row1_37_17) (Horizontal.one row1_37_18))))))

theorem row1_38_0 : Row true 38 0 :=
  s19736

theorem row1_38_1 : Row true 38 1 :=
  s19737

theorem row1_38_2 : Row true 38 2 :=
  s19738

theorem row1_38_3 : Row true 38 3 :=
  s19739

theorem row1_38_4 : Row true 38 4 :=
  s19740

theorem row1_38_5 : Row true 38 5 :=
  s19741

theorem row1_38_6 : Row true 38 6 :=
  s19742

theorem row1_38_7 : Row true 38 7 :=
  s19743

theorem row1_38_8 : Row true 38 8 :=
  s19744

theorem row1_38_9 : Row true 38 9 :=
  s19745

theorem row1_38_10 : Row true 38 10 :=
  s19746

theorem row1_38_11 : Row true 38 11 :=
  s19747

theorem row1_38_12 : Row true 38 12 :=
  s19748

theorem row1_38_13 : Row true 38 13 :=
  s19749

theorem row1_38_14 : Row true 38 14 :=
  s19750

theorem row1_38_15 : Row true 38 15 :=
  s19751

theorem row1_38_16 : Row true 38 16 :=
  s19752

theorem row1_38_17 : Row true 38 17 :=
  s19753

theorem row1_38_18 : Row true 38 18 :=
  s19754

theorem row1_38_19 : Row true 38 19 :=
  s19755

theorem vert1_38 : Vertical true 38 39 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_38_0) (Horizontal.one row1_38_1)) (Horizontal.join (Horizontal.one row1_38_2) (Horizontal.join (Horizontal.one row1_38_3) (Horizontal.one row1_38_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_38_5) (Horizontal.one row1_38_6)) (Horizontal.join (Horizontal.one row1_38_7) (Horizontal.join (Horizontal.one row1_38_8) (Horizontal.one row1_38_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_38_10) (Horizontal.one row1_38_11)) (Horizontal.join (Horizontal.one row1_38_12) (Horizontal.join (Horizontal.one row1_38_13) (Horizontal.one row1_38_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_38_15) (Horizontal.one row1_38_16)) (Horizontal.join (Horizontal.one row1_38_17) (Horizontal.join (Horizontal.one row1_38_18) (Horizontal.one row1_38_19))))))

theorem row1_39_0 : Row true 39 0 :=
  s19756

theorem row1_39_1 : Row true 39 1 :=
  s19757

theorem row1_39_2 : Row true 39 2 :=
  s19758

theorem row1_39_3 : Row true 39 3 :=
  s19759

theorem row1_39_4 : Row true 39 4 :=
  s19760

theorem row1_39_5 : Row true 39 5 :=
  s19761

theorem row1_39_6 : Row true 39 6 :=
  s19762

theorem row1_39_7 : Row true 39 7 :=
  s19763

theorem row1_39_8 : Row true 39 8 :=
  s19764

theorem row1_39_9 : Row true 39 9 :=
  s19765

theorem row1_39_10 : Row true 39 10 :=
  s19766

theorem row1_39_11 : Row true 39 11 :=
  s19767

theorem row1_39_12 : Row true 39 12 :=
  s19768

theorem row1_39_13 : Row true 39 13 :=
  s19769

theorem row1_39_14 : Row true 39 14 :=
  s19770

theorem row1_39_15 : Row true 39 15 :=
  s19771

theorem row1_39_16 : Row true 39 16 :=
  s19772

theorem row1_39_17 : Row true 39 17 :=
  s19773

theorem row1_39_18 : Row true 39 18 :=
  s19774

theorem row1_39_19 : Row true 39 19 :=
  s19775

theorem vert1_39 : Vertical true 39 40 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_39_0) (Horizontal.one row1_39_1)) (Horizontal.join (Horizontal.one row1_39_2) (Horizontal.join (Horizontal.one row1_39_3) (Horizontal.one row1_39_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_39_5) (Horizontal.one row1_39_6)) (Horizontal.join (Horizontal.one row1_39_7) (Horizontal.join (Horizontal.one row1_39_8) (Horizontal.one row1_39_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_39_10) (Horizontal.one row1_39_11)) (Horizontal.join (Horizontal.one row1_39_12) (Horizontal.join (Horizontal.one row1_39_13) (Horizontal.one row1_39_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_39_15) (Horizontal.one row1_39_16)) (Horizontal.join (Horizontal.one row1_39_17) (Horizontal.join (Horizontal.one row1_39_18) (Horizontal.one row1_39_19))))))

theorem row1_40_0 : Row true 40 0 :=
  s19776

theorem row1_40_1 : Row true 40 1 :=
  s19777

theorem row1_40_2 : Row true 40 2 :=
  s19778

theorem row1_40_3 : Row true 40 3 :=
  s19779

theorem row1_40_4 : Row true 40 4 :=
  s19780

theorem row1_40_5 : Row true 40 5 :=
  s19781

theorem row1_40_6 : Row true 40 6 :=
  s19782

theorem row1_40_7 : Row true 40 7 :=
  s19783

theorem row1_40_8 : Row true 40 8 :=
  s19784

theorem row1_40_9 : Row true 40 9 :=
  s19785

theorem row1_40_10 : Row true 40 10 :=
  s19786

theorem row1_40_11 : Row true 40 11 :=
  s19787

theorem row1_40_12 : Row true 40 12 :=
  s19788

theorem row1_40_13 : Row true 40 13 :=
  s19789

theorem row1_40_14 : Row true 40 14 :=
  s19790

theorem row1_40_15 : Row true 40 15 :=
  s19791

theorem row1_40_16 : Row true 40 16 :=
  s19792

theorem row1_40_17 : Row true 40 17 :=
  s19793

theorem row1_40_18 : Row true 40 18 :=
  s19794

theorem row1_40_19 : Row true 40 19 :=
  s19795

theorem row1_40_20 : Row true 40 20 :=
  s19796

theorem vert1_40 : Vertical true 40 41 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_40_0) (Horizontal.one row1_40_1)) (Horizontal.join (Horizontal.one row1_40_2) (Horizontal.join (Horizontal.one row1_40_3) (Horizontal.one row1_40_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_40_5) (Horizontal.one row1_40_6)) (Horizontal.join (Horizontal.one row1_40_7) (Horizontal.join (Horizontal.one row1_40_8) (Horizontal.one row1_40_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_40_10) (Horizontal.one row1_40_11)) (Horizontal.join (Horizontal.one row1_40_12) (Horizontal.join (Horizontal.one row1_40_13) (Horizontal.one row1_40_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_40_15) (Horizontal.join (Horizontal.one row1_40_16) (Horizontal.one row1_40_17))) (Horizontal.join (Horizontal.one row1_40_18) (Horizontal.join (Horizontal.one row1_40_19) (Horizontal.one row1_40_20))))))

theorem row1_41_0 : Row true 41 0 :=
  s19797

theorem row1_41_1 : Row true 41 1 :=
  s19798

theorem row1_41_2 : Row true 41 2 :=
  s19799

theorem row1_41_3 : Row true 41 3 :=
  s19800

theorem row1_41_4 : Row true 41 4 :=
  s19801

theorem row1_41_5 : Row true 41 5 :=
  s19802

theorem row1_41_6 : Row true 41 6 :=
  s19803

theorem row1_41_7 : Row true 41 7 :=
  s19804

theorem row1_41_8 : Row true 41 8 :=
  s19805

theorem row1_41_9 : Row true 41 9 :=
  s19806

theorem row1_41_10 : Row true 41 10 :=
  s19807

theorem row1_41_11 : Row true 41 11 :=
  s19808

theorem row1_41_12 : Row true 41 12 :=
  s19809

theorem row1_41_13 : Row true 41 13 :=
  s19810

theorem row1_41_14 : Row true 41 14 :=
  s19811

theorem row1_41_15 : Row true 41 15 :=
  s19812

theorem row1_41_16 : Row true 41 16 :=
  s19813

theorem row1_41_17 : Row true 41 17 :=
  s19814

theorem row1_41_18 : Row true 41 18 :=
  s19815

theorem row1_41_19 : Row true 41 19 :=
  s19816

theorem row1_41_20 : Row true 41 20 :=
  s19817

theorem vert1_41 : Vertical true 41 42 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_41_0) (Horizontal.one row1_41_1)) (Horizontal.join (Horizontal.one row1_41_2) (Horizontal.join (Horizontal.one row1_41_3) (Horizontal.one row1_41_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_41_5) (Horizontal.one row1_41_6)) (Horizontal.join (Horizontal.one row1_41_7) (Horizontal.join (Horizontal.one row1_41_8) (Horizontal.one row1_41_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_41_10) (Horizontal.one row1_41_11)) (Horizontal.join (Horizontal.one row1_41_12) (Horizontal.join (Horizontal.one row1_41_13) (Horizontal.one row1_41_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_41_15) (Horizontal.join (Horizontal.one row1_41_16) (Horizontal.one row1_41_17))) (Horizontal.join (Horizontal.one row1_41_18) (Horizontal.join (Horizontal.one row1_41_19) (Horizontal.one row1_41_20))))))

theorem row1_42_0 : Row true 42 0 :=
  s19818

theorem row1_42_1 : Row true 42 1 :=
  s19819

theorem row1_42_2 : Row true 42 2 :=
  s19820

theorem row1_42_3 : Row true 42 3 :=
  s19821

theorem row1_42_4 : Row true 42 4 :=
  s19822

theorem row1_42_5 : Row true 42 5 :=
  s19823

theorem row1_42_6 : Row true 42 6 :=
  s19824

theorem row1_42_7 : Row true 42 7 :=
  s19825

theorem row1_42_8 : Row true 42 8 :=
  s19826

theorem row1_42_9 : Row true 42 9 :=
  s19827

theorem row1_42_10 : Row true 42 10 :=
  s19828

theorem row1_42_11 : Row true 42 11 :=
  s19829

theorem row1_42_12 : Row true 42 12 :=
  s19830

theorem row1_42_13 : Row true 42 13 :=
  s19831

theorem row1_42_14 : Row true 42 14 :=
  s19832

theorem row1_42_15 : Row true 42 15 :=
  s19833

theorem row1_42_16 : Row true 42 16 :=
  s19834

theorem row1_42_17 : Row true 42 17 :=
  s19835

theorem row1_42_18 : Row true 42 18 :=
  s19836

theorem row1_42_19 : Row true 42 19 :=
  s19837

theorem row1_42_20 : Row true 42 20 :=
  s19838

theorem row1_42_21 : Row true 42 21 :=
  s19839

theorem vert1_42 : Vertical true 42 43 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_42_0) (Horizontal.one row1_42_1)) (Horizontal.join (Horizontal.one row1_42_2) (Horizontal.join (Horizontal.one row1_42_3) (Horizontal.one row1_42_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_42_5) (Horizontal.join (Horizontal.one row1_42_6) (Horizontal.one row1_42_7))) (Horizontal.join (Horizontal.one row1_42_8) (Horizontal.join (Horizontal.one row1_42_9) (Horizontal.one row1_42_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_42_11) (Horizontal.one row1_42_12)) (Horizontal.join (Horizontal.one row1_42_13) (Horizontal.join (Horizontal.one row1_42_14) (Horizontal.one row1_42_15)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_42_16) (Horizontal.join (Horizontal.one row1_42_17) (Horizontal.one row1_42_18))) (Horizontal.join (Horizontal.one row1_42_19) (Horizontal.join (Horizontal.one row1_42_20) (Horizontal.one row1_42_21))))))

theorem row1_43_0 : Row true 43 0 :=
  s19840

theorem row1_43_1 : Row true 43 1 :=
  s19841

theorem row1_43_2 : Row true 43 2 :=
  s19842

theorem row1_43_3 : Row true 43 3 :=
  s19843

theorem row1_43_4 : Row true 43 4 :=
  s19844

theorem row1_43_5 : Row true 43 5 :=
  s19845

theorem row1_43_6 : Row true 43 6 :=
  s19846

theorem row1_43_7 : Row true 43 7 :=
  s19847

theorem row1_43_8 : Row true 43 8 :=
  s19848

theorem row1_43_9 : Row true 43 9 :=
  s19849

theorem row1_43_10 : Row true 43 10 :=
  s19850

theorem row1_43_11 : Row true 43 11 :=
  s19851

theorem row1_43_12 : Row true 43 12 :=
  s19852

theorem row1_43_13 : Row true 43 13 :=
  s19853

theorem row1_43_14 : Row true 43 14 :=
  s19854

theorem row1_43_15 : Row true 43 15 :=
  s19855

theorem row1_43_16 : Row true 43 16 :=
  s19856

theorem row1_43_17 : Row true 43 17 :=
  s19857

theorem row1_43_18 : Row true 43 18 :=
  s19858

theorem row1_43_19 : Row true 43 19 :=
  s19859

theorem row1_43_20 : Row true 43 20 :=
  s19860

theorem row1_43_21 : Row true 43 21 :=
  s19861

theorem vert1_43 : Vertical true 43 44 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_43_0) (Horizontal.one row1_43_1)) (Horizontal.join (Horizontal.one row1_43_2) (Horizontal.join (Horizontal.one row1_43_3) (Horizontal.one row1_43_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_43_5) (Horizontal.join (Horizontal.one row1_43_6) (Horizontal.one row1_43_7))) (Horizontal.join (Horizontal.one row1_43_8) (Horizontal.join (Horizontal.one row1_43_9) (Horizontal.one row1_43_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_43_11) (Horizontal.one row1_43_12)) (Horizontal.join (Horizontal.one row1_43_13) (Horizontal.join (Horizontal.one row1_43_14) (Horizontal.one row1_43_15)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_43_16) (Horizontal.join (Horizontal.one row1_43_17) (Horizontal.one row1_43_18))) (Horizontal.join (Horizontal.one row1_43_19) (Horizontal.join (Horizontal.one row1_43_20) (Horizontal.one row1_43_21))))))

theorem row1_44_0 : Row true 44 0 :=
  s19862

theorem row1_44_1 : Row true 44 1 :=
  s19863

theorem row1_44_2 : Row true 44 2 :=
  s19864

theorem row1_44_3 : Row true 44 3 :=
  s19865

theorem row1_44_4 : Row true 44 4 :=
  s19866

theorem row1_44_5 : Row true 44 5 :=
  s19867

theorem row1_44_6 : Row true 44 6 :=
  s19868

theorem row1_44_7 : Row true 44 7 :=
  s19869

theorem row1_44_8 : Row true 44 8 :=
  s19870

theorem row1_44_9 : Row true 44 9 :=
  s19871

theorem row1_44_10 : Row true 44 10 :=
  s19872

theorem row1_44_11 : Row true 44 11 :=
  s19873

theorem row1_44_12 : Row true 44 12 :=
  s19874

theorem row1_44_13 : Row true 44 13 :=
  s19875

theorem row1_44_14 : Row true 44 14 :=
  s19876

theorem row1_44_15 : Row true 44 15 :=
  s19877

theorem row1_44_16 : Row true 44 16 :=
  s19878

theorem row1_44_17 : Row true 44 17 :=
  s19879

theorem row1_44_18 : Row true 44 18 :=
  s19880

theorem row1_44_19 : Row true 44 19 :=
  s19881

theorem row1_44_20 : Row true 44 20 :=
  s19882

theorem row1_44_21 : Row true 44 21 :=
  s19883

theorem row1_44_22 : Row true 44 22 :=
  s19884

theorem vert1_44 : Vertical true 44 45 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_44_0) (Horizontal.one row1_44_1)) (Horizontal.join (Horizontal.one row1_44_2) (Horizontal.join (Horizontal.one row1_44_3) (Horizontal.one row1_44_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_44_5) (Horizontal.join (Horizontal.one row1_44_6) (Horizontal.one row1_44_7))) (Horizontal.join (Horizontal.one row1_44_8) (Horizontal.join (Horizontal.one row1_44_9) (Horizontal.one row1_44_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_44_11) (Horizontal.join (Horizontal.one row1_44_12) (Horizontal.one row1_44_13))) (Horizontal.join (Horizontal.one row1_44_14) (Horizontal.join (Horizontal.one row1_44_15) (Horizontal.one row1_44_16)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_44_17) (Horizontal.join (Horizontal.one row1_44_18) (Horizontal.one row1_44_19))) (Horizontal.join (Horizontal.one row1_44_20) (Horizontal.join (Horizontal.one row1_44_21) (Horizontal.one row1_44_22))))))

theorem row1_45_0 : Row true 45 0 :=
  s19885

theorem row1_45_1 : Row true 45 1 :=
  s19886

theorem row1_45_2 : Row true 45 2 :=
  s19887

theorem row1_45_3 : Row true 45 3 :=
  s19888

theorem row1_45_4 : Row true 45 4 :=
  s19889

theorem row1_45_5 : Row true 45 5 :=
  s19890

theorem row1_45_6 : Row true 45 6 :=
  s19891

theorem row1_45_7 : Row true 45 7 :=
  s19892

theorem row1_45_8 : Row true 45 8 :=
  s19893

theorem row1_45_9 : Row true 45 9 :=
  s19894

theorem row1_45_10 : Row true 45 10 :=
  s19895

theorem row1_45_11 : Row true 45 11 :=
  s19896

theorem row1_45_12 : Row true 45 12 :=
  s19897

theorem row1_45_13 : Row true 45 13 :=
  s19898

theorem row1_45_14 : Row true 45 14 :=
  s19899

theorem row1_45_15 : Row true 45 15 :=
  s19900

theorem row1_45_16 : Row true 45 16 :=
  s19901

theorem row1_45_17 : Row true 45 17 :=
  s19902

theorem row1_45_18 : Row true 45 18 :=
  s19903

theorem row1_45_19 : Row true 45 19 :=
  s19904

theorem row1_45_20 : Row true 45 20 :=
  s19905

theorem row1_45_21 : Row true 45 21 :=
  s19906

theorem row1_45_22 : Row true 45 22 :=
  s19907

theorem vert1_45 : Vertical true 45 46 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_45_0) (Horizontal.one row1_45_1)) (Horizontal.join (Horizontal.one row1_45_2) (Horizontal.join (Horizontal.one row1_45_3) (Horizontal.one row1_45_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_45_5) (Horizontal.join (Horizontal.one row1_45_6) (Horizontal.one row1_45_7))) (Horizontal.join (Horizontal.one row1_45_8) (Horizontal.join (Horizontal.one row1_45_9) (Horizontal.one row1_45_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row1_45_11) (Horizontal.join (Horizontal.one row1_45_12) (Horizontal.one row1_45_13))) (Horizontal.join (Horizontal.one row1_45_14) (Horizontal.join (Horizontal.one row1_45_15) (Horizontal.one row1_45_16)))) (Horizontal.join (Horizontal.join (Horizontal.one row1_45_17) (Horizontal.join (Horizontal.one row1_45_18) (Horizontal.one row1_45_19))) (Horizontal.join (Horizontal.one row1_45_20) (Horizontal.join (Horizontal.one row1_45_21) (Horizontal.one row1_45_22))))))

end BealWork.Packed
