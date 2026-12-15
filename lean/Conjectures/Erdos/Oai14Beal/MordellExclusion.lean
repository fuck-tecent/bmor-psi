import Conjectures.Erdos.Oai14Beal.Tape00
import Conjectures.Erdos.Oai14Beal.Tape01
import Conjectures.Erdos.Oai14Beal.Tape02
import Conjectures.Erdos.Oai14Beal.Tape03
import Conjectures.Erdos.Oai14Beal.Tape04
import Conjectures.Erdos.Oai14Beal.Tape05
import Conjectures.Erdos.Oai14Beal.Tape06
import Conjectures.Erdos.Oai14Beal.Tape07
import Conjectures.Erdos.Oai14Beal.Tape08
import Conjectures.Erdos.Oai14Beal.Tape09
import Conjectures.Erdos.Oai14Beal.Tape10
import Conjectures.Erdos.Oai14Beal.Tape11
import Conjectures.Erdos.Oai14Beal.Tape12
import Conjectures.Erdos.Oai14Beal.Tape13
import Conjectures.Erdos.Oai14Beal.Tape14

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
namespace OAI.NumberTheory.Beal.Mordell
theorem exclusion : Exclusion :=
  Chunk.all
  (Chunk.join
    (Chunk.join
      (Chunk.join
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece0 (Chunk.join piece1 piece2))
                  (Chunk.join (Chunk.join piece3 piece4) (Chunk.join piece5 piece6)))
                (Chunk.join
                  (Chunk.join piece7 (Chunk.join piece8 piece9))
                  (Chunk.join (Chunk.join piece10 piece11) (Chunk.join piece12 piece13))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece14 (Chunk.join piece15 piece16))
                  (Chunk.join (Chunk.join piece17 piece18) (Chunk.join piece19 piece20)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece21 piece22) (Chunk.join piece23 piece24))
                  (Chunk.join (Chunk.join piece25 piece26) (Chunk.join piece27 piece28)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece29 (Chunk.join piece30 piece31))
                  (Chunk.join (Chunk.join piece32 piece33) (Chunk.join piece34 piece35)))
                (Chunk.join
                  (Chunk.join piece36 (Chunk.join piece37 piece38))
                  (Chunk.join (Chunk.join piece39 piece40) (Chunk.join piece41 piece42))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece43 (Chunk.join piece44 piece45))
                  (Chunk.join (Chunk.join piece46 piece47) (Chunk.join piece48 piece49)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece50 piece51) (Chunk.join piece52 piece53))
                  (Chunk.join (Chunk.join piece54 piece55) (Chunk.join piece56 piece57))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece58 (Chunk.join piece59 piece60))
                  (Chunk.join (Chunk.join piece61 piece62) (Chunk.join piece63 piece64)))
                (Chunk.join
                  (Chunk.join piece65 (Chunk.join piece66 piece67))
                  (Chunk.join (Chunk.join piece68 piece69) (Chunk.join piece70 piece71))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece72 (Chunk.join piece73 piece74))
                  (Chunk.join (Chunk.join piece75 piece76) (Chunk.join piece77 piece78)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece79 piece80) (Chunk.join piece81 piece82))
                  (Chunk.join (Chunk.join piece83 piece84) (Chunk.join piece85 piece86)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece87 (Chunk.join piece88 piece89))
                  (Chunk.join (Chunk.join piece90 piece91) (Chunk.join piece92 piece93)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece94 piece95) (Chunk.join piece96 piece97))
                  (Chunk.join (Chunk.join piece98 piece99) (Chunk.join piece100 piece101))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece102 (Chunk.join piece103 piece104))
                  (Chunk.join (Chunk.join piece105 piece106) (Chunk.join piece107 piece108)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece109 piece110) (Chunk.join piece111 piece112))
                  (Chunk.join (Chunk.join piece113 piece114) (Chunk.join piece115 piece116)))))))
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece117 (Chunk.join piece118 piece119))
                  (Chunk.join (Chunk.join piece120 piece121) (Chunk.join piece122 piece123)))
                (Chunk.join
                  (Chunk.join piece124 (Chunk.join piece125 piece126))
                  (Chunk.join (Chunk.join piece127 piece128) (Chunk.join piece129 piece130))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece131 (Chunk.join piece132 piece133))
                  (Chunk.join (Chunk.join piece134 piece135) (Chunk.join piece136 piece137)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece138 piece139) (Chunk.join piece140 piece141))
                  (Chunk.join (Chunk.join piece142 piece143) (Chunk.join piece144 piece145)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece146 (Chunk.join piece147 piece148))
                  (Chunk.join (Chunk.join piece149 piece150) (Chunk.join piece151 piece152)))
                (Chunk.join
                  (Chunk.join piece153 (Chunk.join piece154 piece155))
                  (Chunk.join (Chunk.join piece156 piece157) (Chunk.join piece158 piece159))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece160 (Chunk.join piece161 piece162))
                  (Chunk.join (Chunk.join piece163 piece164) (Chunk.join piece165 piece166)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece167 piece168) (Chunk.join piece169 piece170))
                  (Chunk.join (Chunk.join piece171 piece172) (Chunk.join piece173 piece174))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece175 (Chunk.join piece176 piece177))
                  (Chunk.join (Chunk.join piece178 piece179) (Chunk.join piece180 piece181)))
                (Chunk.join
                  (Chunk.join piece182 (Chunk.join piece183 piece184))
                  (Chunk.join (Chunk.join piece185 piece186) (Chunk.join piece187 piece188))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece189 (Chunk.join piece190 piece191))
                  (Chunk.join (Chunk.join piece192 piece193) (Chunk.join piece194 piece195)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece196 piece197) (Chunk.join piece198 piece199))
                  (Chunk.join (Chunk.join piece200 piece201) (Chunk.join piece202 piece203)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece204 (Chunk.join piece205 piece206))
                  (Chunk.join (Chunk.join piece207 piece208) (Chunk.join piece209 piece210)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece211 piece212) (Chunk.join piece213 piece214))
                  (Chunk.join (Chunk.join piece215 piece216) (Chunk.join piece217 piece218))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece219 (Chunk.join piece220 piece221))
                  (Chunk.join (Chunk.join piece222 piece223) (Chunk.join piece224 piece225)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece226 piece227) (Chunk.join piece228 piece229))
                  (Chunk.join (Chunk.join piece230 piece231) (Chunk.join piece232 piece233))))))))
      (Chunk.join
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece234 (Chunk.join piece235 piece236))
                  (Chunk.join (Chunk.join piece237 piece238) (Chunk.join piece239 piece240)))
                (Chunk.join
                  (Chunk.join piece241 (Chunk.join piece242 piece243))
                  (Chunk.join (Chunk.join piece244 piece245) (Chunk.join piece246 piece247))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece248 (Chunk.join piece249 piece250))
                  (Chunk.join (Chunk.join piece251 piece252) (Chunk.join piece253 piece254)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece255 piece256) (Chunk.join piece257 piece258))
                  (Chunk.join (Chunk.join piece259 piece260) (Chunk.join piece261 piece262)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece263 (Chunk.join piece264 piece265))
                  (Chunk.join (Chunk.join piece266 piece267) (Chunk.join piece268 piece269)))
                (Chunk.join
                  (Chunk.join piece270 (Chunk.join piece271 piece272))
                  (Chunk.join (Chunk.join piece273 piece274) (Chunk.join piece275 piece276))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece277 (Chunk.join piece278 piece279))
                  (Chunk.join (Chunk.join piece280 piece281) (Chunk.join piece282 piece283)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece284 piece285) (Chunk.join piece286 piece287))
                  (Chunk.join (Chunk.join piece288 piece289) (Chunk.join piece290 piece291))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece292 (Chunk.join piece293 piece294))
                  (Chunk.join (Chunk.join piece295 piece296) (Chunk.join piece297 piece298)))
                (Chunk.join
                  (Chunk.join piece299 (Chunk.join piece300 piece301))
                  (Chunk.join (Chunk.join piece302 piece303) (Chunk.join piece304 piece305))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece306 (Chunk.join piece307 piece308))
                  (Chunk.join (Chunk.join piece309 piece310) (Chunk.join piece311 piece312)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece313 piece314) (Chunk.join piece315 piece316))
                  (Chunk.join (Chunk.join piece317 piece318) (Chunk.join piece319 piece320)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece321 (Chunk.join piece322 piece323))
                  (Chunk.join (Chunk.join piece324 piece325) (Chunk.join piece326 piece327)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece328 piece329) (Chunk.join piece330 piece331))
                  (Chunk.join (Chunk.join piece332 piece333) (Chunk.join piece334 piece335))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece336 (Chunk.join piece337 piece338))
                  (Chunk.join (Chunk.join piece339 piece340) (Chunk.join piece341 piece342)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece343 piece344) (Chunk.join piece345 piece346))
                  (Chunk.join (Chunk.join piece347 piece348) (Chunk.join piece349 piece350)))))))
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece351 (Chunk.join piece352 piece353))
                  (Chunk.join (Chunk.join piece354 piece355) (Chunk.join piece356 piece357)))
                (Chunk.join
                  (Chunk.join piece358 (Chunk.join piece359 piece360))
                  (Chunk.join (Chunk.join piece361 piece362) (Chunk.join piece363 piece364))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece365 (Chunk.join piece366 piece367))
                  (Chunk.join (Chunk.join piece368 piece369) (Chunk.join piece370 piece371)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece372 piece373) (Chunk.join piece374 piece375))
                  (Chunk.join (Chunk.join piece376 piece377) (Chunk.join piece378 piece379)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece380 (Chunk.join piece381 piece382))
                  (Chunk.join (Chunk.join piece383 piece384) (Chunk.join piece385 piece386)))
                (Chunk.join
                  (Chunk.join piece387 (Chunk.join piece388 piece389))
                  (Chunk.join (Chunk.join piece390 piece391) (Chunk.join piece392 piece393))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece394 (Chunk.join piece395 piece396))
                  (Chunk.join (Chunk.join piece397 piece398) (Chunk.join piece399 piece400)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece401 piece402) (Chunk.join piece403 piece404))
                  (Chunk.join (Chunk.join piece405 piece406) (Chunk.join piece407 piece408))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece409 (Chunk.join piece410 piece411))
                  (Chunk.join (Chunk.join piece412 piece413) (Chunk.join piece414 piece415)))
                (Chunk.join
                  (Chunk.join piece416 (Chunk.join piece417 piece418))
                  (Chunk.join (Chunk.join piece419 piece420) (Chunk.join piece421 piece422))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece423 (Chunk.join piece424 piece425))
                  (Chunk.join (Chunk.join piece426 piece427) (Chunk.join piece428 piece429)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece430 piece431) (Chunk.join piece432 piece433))
                  (Chunk.join (Chunk.join piece434 piece435) (Chunk.join piece436 piece437)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece438 (Chunk.join piece439 piece440))
                  (Chunk.join (Chunk.join piece441 piece442) (Chunk.join piece443 piece444)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece445 piece446) (Chunk.join piece447 piece448))
                  (Chunk.join (Chunk.join piece449 piece450) (Chunk.join piece451 piece452))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece453 (Chunk.join piece454 piece455))
                  (Chunk.join (Chunk.join piece456 piece457) (Chunk.join piece458 piece459)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece460 piece461) (Chunk.join piece462 piece463))
                  (Chunk.join (Chunk.join piece464 piece465) (Chunk.join piece466 piece467)))))))))
    (Chunk.join
      (Chunk.join
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece468 (Chunk.join piece469 piece470))
                  (Chunk.join (Chunk.join piece471 piece472) (Chunk.join piece473 piece474)))
                (Chunk.join
                  (Chunk.join piece475 (Chunk.join piece476 piece477))
                  (Chunk.join (Chunk.join piece478 piece479) (Chunk.join piece480 piece481))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece482 (Chunk.join piece483 piece484))
                  (Chunk.join (Chunk.join piece485 piece486) (Chunk.join piece487 piece488)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece489 piece490) (Chunk.join piece491 piece492))
                  (Chunk.join (Chunk.join piece493 piece494) (Chunk.join piece495 piece496)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece497 (Chunk.join piece498 piece499))
                  (Chunk.join (Chunk.join piece500 piece501) (Chunk.join piece502 piece503)))
                (Chunk.join
                  (Chunk.join piece504 (Chunk.join piece505 piece506))
                  (Chunk.join (Chunk.join piece507 piece508) (Chunk.join piece509 piece510))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece511 (Chunk.join piece512 piece513))
                  (Chunk.join (Chunk.join piece514 piece515) (Chunk.join piece516 piece517)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece518 piece519) (Chunk.join piece520 piece521))
                  (Chunk.join (Chunk.join piece522 piece523) (Chunk.join piece524 piece525))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece526 (Chunk.join piece527 piece528))
                  (Chunk.join (Chunk.join piece529 piece530) (Chunk.join piece531 piece532)))
                (Chunk.join
                  (Chunk.join piece533 (Chunk.join piece534 piece535))
                  (Chunk.join (Chunk.join piece536 piece537) (Chunk.join piece538 piece539))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece540 (Chunk.join piece541 piece542))
                  (Chunk.join (Chunk.join piece543 piece544) (Chunk.join piece545 piece546)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece547 piece548) (Chunk.join piece549 piece550))
                  (Chunk.join (Chunk.join piece551 piece552) (Chunk.join piece553 piece554)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece555 (Chunk.join piece556 piece557))
                  (Chunk.join (Chunk.join piece558 piece559) (Chunk.join piece560 piece561)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece562 piece563) (Chunk.join piece564 piece565))
                  (Chunk.join (Chunk.join piece566 piece567) (Chunk.join piece568 piece569))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece570 (Chunk.join piece571 piece572))
                  (Chunk.join (Chunk.join piece573 piece574) (Chunk.join piece575 piece576)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece577 piece578) (Chunk.join piece579 piece580))
                  (Chunk.join (Chunk.join piece581 piece582) (Chunk.join piece583 piece584)))))))
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece585 (Chunk.join piece586 piece587))
                  (Chunk.join (Chunk.join piece588 piece589) (Chunk.join piece590 piece591)))
                (Chunk.join
                  (Chunk.join piece592 (Chunk.join piece593 piece594))
                  (Chunk.join (Chunk.join piece595 piece596) (Chunk.join piece597 piece598))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece599 (Chunk.join piece600 piece601))
                  (Chunk.join (Chunk.join piece602 piece603) (Chunk.join piece604 piece605)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece606 piece607) (Chunk.join piece608 piece609))
                  (Chunk.join (Chunk.join piece610 piece611) (Chunk.join piece612 piece613)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece614 (Chunk.join piece615 piece616))
                  (Chunk.join (Chunk.join piece617 piece618) (Chunk.join piece619 piece620)))
                (Chunk.join
                  (Chunk.join piece621 (Chunk.join piece622 piece623))
                  (Chunk.join (Chunk.join piece624 piece625) (Chunk.join piece626 piece627))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece628 (Chunk.join piece629 piece630))
                  (Chunk.join (Chunk.join piece631 piece632) (Chunk.join piece633 piece634)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece635 piece636) (Chunk.join piece637 piece638))
                  (Chunk.join (Chunk.join piece639 piece640) (Chunk.join piece641 piece642))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece643 (Chunk.join piece644 piece645))
                  (Chunk.join (Chunk.join piece646 piece647) (Chunk.join piece648 piece649)))
                (Chunk.join
                  (Chunk.join piece650 (Chunk.join piece651 piece652))
                  (Chunk.join (Chunk.join piece653 piece654) (Chunk.join piece655 piece656))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece657 (Chunk.join piece658 piece659))
                  (Chunk.join (Chunk.join piece660 piece661) (Chunk.join piece662 piece663)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece664 piece665) (Chunk.join piece666 piece667))
                  (Chunk.join (Chunk.join piece668 piece669) (Chunk.join piece670 piece671)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece672 (Chunk.join piece673 piece674))
                  (Chunk.join (Chunk.join piece675 piece676) (Chunk.join piece677 piece678)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece679 piece680) (Chunk.join piece681 piece682))
                  (Chunk.join (Chunk.join piece683 piece684) (Chunk.join piece685 piece686))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece687 (Chunk.join piece688 piece689))
                  (Chunk.join (Chunk.join piece690 piece691) (Chunk.join piece692 piece693)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece694 piece695) (Chunk.join piece696 piece697))
                  (Chunk.join (Chunk.join piece698 piece699) (Chunk.join piece700 piece701))))))))
      (Chunk.join
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece702 (Chunk.join piece703 piece704))
                  (Chunk.join (Chunk.join piece705 piece706) (Chunk.join piece707 piece708)))
                (Chunk.join
                  (Chunk.join piece709 (Chunk.join piece710 piece711))
                  (Chunk.join (Chunk.join piece712 piece713) (Chunk.join piece714 piece715))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece716 (Chunk.join piece717 piece718))
                  (Chunk.join (Chunk.join piece719 piece720) (Chunk.join piece721 piece722)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece723 piece724) (Chunk.join piece725 piece726))
                  (Chunk.join (Chunk.join piece727 piece728) (Chunk.join piece729 piece730)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece731 (Chunk.join piece732 piece733))
                  (Chunk.join (Chunk.join piece734 piece735) (Chunk.join piece736 piece737)))
                (Chunk.join
                  (Chunk.join piece738 (Chunk.join piece739 piece740))
                  (Chunk.join (Chunk.join piece741 piece742) (Chunk.join piece743 piece744))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece745 (Chunk.join piece746 piece747))
                  (Chunk.join (Chunk.join piece748 piece749) (Chunk.join piece750 piece751)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece752 piece753) (Chunk.join piece754 piece755))
                  (Chunk.join (Chunk.join piece756 piece757) (Chunk.join piece758 piece759))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece760 (Chunk.join piece761 piece762))
                  (Chunk.join (Chunk.join piece763 piece764) (Chunk.join piece765 piece766)))
                (Chunk.join
                  (Chunk.join piece767 (Chunk.join piece768 piece769))
                  (Chunk.join (Chunk.join piece770 piece771) (Chunk.join piece772 piece773))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece774 (Chunk.join piece775 piece776))
                  (Chunk.join (Chunk.join piece777 piece778) (Chunk.join piece779 piece780)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece781 piece782) (Chunk.join piece783 piece784))
                  (Chunk.join (Chunk.join piece785 piece786) (Chunk.join piece787 piece788)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece789 (Chunk.join piece790 piece791))
                  (Chunk.join (Chunk.join piece792 piece793) (Chunk.join piece794 piece795)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece796 piece797) (Chunk.join piece798 piece799))
                  (Chunk.join (Chunk.join piece800 piece801) (Chunk.join piece802 piece803))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece804 (Chunk.join piece805 piece806))
                  (Chunk.join (Chunk.join piece807 piece808) (Chunk.join piece809 piece810)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece811 piece812) (Chunk.join piece813 piece814))
                  (Chunk.join (Chunk.join piece815 piece816) (Chunk.join piece817 piece818)))))))
        (Chunk.join
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece819 (Chunk.join piece820 piece821))
                  (Chunk.join (Chunk.join piece822 piece823) (Chunk.join piece824 piece825)))
                (Chunk.join
                  (Chunk.join piece826 (Chunk.join piece827 piece828))
                  (Chunk.join (Chunk.join piece829 piece830) (Chunk.join piece831 piece832))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece833 (Chunk.join piece834 piece835))
                  (Chunk.join (Chunk.join piece836 piece837) (Chunk.join piece838 piece839)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece840 piece841) (Chunk.join piece842 piece843))
                  (Chunk.join (Chunk.join piece844 piece845) (Chunk.join piece846 piece847)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece848 (Chunk.join piece849 piece850))
                  (Chunk.join (Chunk.join piece851 piece852) (Chunk.join piece853 piece854)))
                (Chunk.join
                  (Chunk.join piece855 (Chunk.join piece856 piece857))
                  (Chunk.join (Chunk.join piece858 piece859) (Chunk.join piece860 piece861))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece862 (Chunk.join piece863 piece864))
                  (Chunk.join (Chunk.join piece865 piece866) (Chunk.join piece867 piece868)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece869 piece870) (Chunk.join piece871 piece872))
                  (Chunk.join (Chunk.join piece873 piece874) (Chunk.join piece875 piece876))))))
          (Chunk.join
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece877 (Chunk.join piece878 piece879))
                  (Chunk.join (Chunk.join piece880 piece881) (Chunk.join piece882 piece883)))
                (Chunk.join
                  (Chunk.join piece884 (Chunk.join piece885 piece886))
                  (Chunk.join (Chunk.join piece887 piece888) (Chunk.join piece889 piece890))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece891 (Chunk.join piece892 piece893))
                  (Chunk.join (Chunk.join piece894 piece895) (Chunk.join piece896 piece897)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece898 piece899) (Chunk.join piece900 piece901))
                  (Chunk.join (Chunk.join piece902 piece903) (Chunk.join piece904 piece905)))))
            (Chunk.join
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece906 (Chunk.join piece907 piece908))
                  (Chunk.join (Chunk.join piece909 piece910) (Chunk.join piece911 piece912)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece913 piece914) (Chunk.join piece915 piece916))
                  (Chunk.join (Chunk.join piece917 piece918) (Chunk.join piece919 piece920))))
              (Chunk.join
                (Chunk.join
                  (Chunk.join piece921 (Chunk.join piece922 piece923))
                  (Chunk.join (Chunk.join piece924 piece925) (Chunk.join piece926 piece927)))
                (Chunk.join
                  (Chunk.join (Chunk.join piece928 piece929) (Chunk.join piece930 piece931))
                  (Chunk.join (Chunk.join piece932 piece933) (Chunk.join piece934 piece935))))))))))

end OAI.NumberTheory.Beal.Mordell
