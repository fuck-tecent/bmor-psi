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

theorem row0_12_0 : Row false 12 0 :=
  s8139

theorem row0_12_1 : Row false 12 1 :=
  (Column.join (Column.join (Column.join (Column.join s8140 s8141) (Column.join s8142 (Column.join s8143 s8144))) (Column.join (Column.join s8145 (Column.join s8146 s8147)) (Column.join s8148 (Column.join s8149 s8150)))) (Column.join (Column.join (Column.join s8151 (Column.join s8152 s8153)) (Column.join s8154 (Column.join s8155 s8156))) (Column.join (Column.join s8157 (Column.join s8158 s8159)) (Column.join s8160 (Column.join s8161 s8162)))))

theorem row0_12_2 : Row false 12 2 :=
  s8163

theorem row0_12_3 : Row false 12 3 :=
  (Column.join (Column.join s8164 s8165) (Column.join s8166 (Column.join s8167 s8168)))

theorem row0_12_4 : Row false 12 4 :=
  s8169

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8180 : Column false 12 5 13 14 :=
  Column.one (Ticket.close (t := ⟨false,12,5,13⟩) (by decide +kernel) s8171 s8172 s8173 s8174 s8175 s8176 s8177 s8178 s8179)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8191 : Column false 12 5 15 16 :=
  Column.one (Ticket.close (t := ⟨false,12,5,15⟩) (by decide +kernel) s8182 s8183 s8184 s8185 s8186 s8187 s8188 s8189 s8190)

theorem row0_12_5 : Row false 12 5 :=
  (Column.join (Column.join (Column.join (Column.join s8170 (Column.join s8180 s8181)) (Column.join s8191 (Column.join s8192 s8193))) (Column.join (Column.join s8194 (Column.join s8195 s8196)) (Column.join (Column.join s8197 s8198) (Column.join s8199 s8200)))) (Column.join (Column.join (Column.join s8201 (Column.join s8202 s8203)) (Column.join s8204 (Column.join s8205 s8206))) (Column.join (Column.join s8207 (Column.join s8208 s8209)) (Column.join (Column.join s8210 s8211) (Column.join s8212 s8213)))))

theorem row0_12_6 : Row false 12 6 :=
  s8214

theorem vert0_12 : Vertical false 12 13 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_12_0) (Horizontal.join (Horizontal.one row0_12_1) (Horizontal.one row0_12_2))) (Horizontal.join (Horizontal.join (Horizontal.one row0_12_3) (Horizontal.one row0_12_4)) (Horizontal.join (Horizontal.one row0_12_5) (Horizontal.one row0_12_6))))

theorem row0_13_0 : Row false 13 0 :=
  (Column.join (Column.join (Column.join (Column.join s8215 s8216) (Column.join s8217 s8218)) (Column.join (Column.join s8219 s8220) (Column.join s8221 s8222))) (Column.join (Column.join (Column.join s8223 s8224) (Column.join s8225 s8226)) (Column.join (Column.join s8227 s8228) (Column.join s8229 (Column.join s8230 s8231)))))

theorem row0_13_1 : Row false 13 1 :=
  (Column.join (Column.join (Column.join (Column.join s8232 s8233) (Column.join s8234 (Column.join s8235 s8236))) (Column.join (Column.join s8237 (Column.join s8238 s8239)) (Column.join s8240 (Column.join s8241 s8242)))) (Column.join (Column.join (Column.join s8243 (Column.join s8244 s8245)) (Column.join s8246 (Column.join s8247 s8248))) (Column.join (Column.join s8249 (Column.join s8250 s8251)) (Column.join s8252 (Column.join s8253 s8254)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8265 : Column false 13 2 14 15 :=
  Column.one (Ticket.close (t := ⟨false,13,2,14⟩) (by decide +kernel) s8256 s8257 s8258 s8259 s8260 s8261 s8262 s8263 s8264)

theorem row0_13_2 : Row false 13 2 :=
  (Column.join (Column.join (Column.join (Column.join s8255 s8265) (Column.join s8266 (Column.join s8267 s8268))) (Column.join (Column.join s8269 s8270) (Column.join s8271 (Column.join s8272 s8273)))) (Column.join (Column.join (Column.join s8274 s8275) (Column.join s8276 (Column.join s8277 s8278))) (Column.join (Column.join s8279 (Column.join s8280 s8281)) (Column.join s8282 (Column.join s8283 s8284)))))

theorem row0_13_3 : Row false 13 3 :=
  (Column.join (Column.join (Column.join (Column.join s8285 s8286) (Column.join s8287 (Column.join s8288 s8289))) (Column.join (Column.join s8290 (Column.join s8291 s8292)) (Column.join s8293 (Column.join s8294 s8295)))) (Column.join (Column.join (Column.join s8296 s8297) (Column.join s8298 (Column.join s8299 s8300))) (Column.join (Column.join s8301 (Column.join s8302 s8303)) (Column.join s8304 (Column.join s8305 s8306)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8317 : Column false 13 4 14 15 :=
  Column.one (Ticket.close (t := ⟨false,13,4,14⟩) (by decide +kernel) s8308 s8309 s8310 s8311 s8312 s8313 s8314 s8315 s8316)

theorem row0_13_4 : Row false 13 4 :=
  (Column.join (Column.join (Column.join (Column.join s8307 (Column.join s8317 s8318)) (Column.join s8319 (Column.join s8320 s8321))) (Column.join (Column.join s8322 (Column.join s8323 s8324)) (Column.join s8325 (Column.join s8326 s8327)))) (Column.join (Column.join (Column.join s8328 (Column.join s8329 s8330)) (Column.join s8331 (Column.join s8332 s8333))) (Column.join (Column.join s8334 (Column.join s8335 s8336)) (Column.join (Column.join s8337 s8338) (Column.join s8339 s8340)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8351 : Column false 13 5 14 15 :=
  Column.one (Ticket.close (t := ⟨false,13,5,14⟩) (by decide +kernel) s8342 s8343 s8344 s8345 s8346 s8347 s8348 s8349 s8350)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8361 : Column false 13 5 15 16 :=
  Column.one (Ticket.close (t := ⟨false,13,5,15⟩) (by decide +kernel) s8352 s8353 s8354 s8355 s8356 s8357 s8358 s8359 s8360)

theorem row0_13_5 : Row false 13 5 :=
  (Column.join (Column.join (Column.join (Column.join s8341 (Column.join s8351 s8361)) (Column.join s8362 (Column.join s8363 s8364))) (Column.join (Column.join s8365 (Column.join s8366 s8367)) (Column.join s8368 (Column.join s8369 s8370)))) (Column.join (Column.join (Column.join s8371 (Column.join s8372 s8373)) (Column.join s8374 (Column.join s8375 s8376))) (Column.join (Column.join s8377 (Column.join s8378 s8379)) (Column.join (Column.join s8380 s8381) (Column.join s8382 s8383)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8393 : Column false 13 6 13 14 :=
  Column.one (Ticket.close (t := ⟨false,13,6,13⟩) (by decide +kernel) s8384 s8385 s8386 s8387 s8388 s8389 s8390 s8391 s8392)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8403 : Column false 13 6 14 15 :=
  Column.one (Ticket.close (t := ⟨false,13,6,14⟩) (by decide +kernel) s8394 s8395 s8396 s8397 s8398 s8399 s8400 s8401 s8402)

theorem row0_13_6 : Row false 13 6 :=
  (Column.join (Column.join (Column.join (Column.join s8393 s8403) (Column.join s8404 (Column.join s8405 s8406))) (Column.join (Column.join s8407 (Column.join s8408 s8409)) (Column.join s8410 (Column.join s8411 s8412)))) (Column.join (Column.join (Column.join s8413 (Column.join s8414 s8415)) (Column.join s8416 (Column.join s8417 s8418))) (Column.join (Column.join s8419 (Column.join s8420 s8421)) (Column.join s8422 (Column.join s8423 s8424)))))

theorem vert0_13 : Vertical false 13 14 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_13_0) (Horizontal.join (Horizontal.one row0_13_1) (Horizontal.one row0_13_2))) (Horizontal.join (Horizontal.join (Horizontal.one row0_13_3) (Horizontal.one row0_13_4)) (Horizontal.join (Horizontal.one row0_13_5) (Horizontal.one row0_13_6))))

theorem row0_14_0 : Row false 14 0 :=
  (Column.join (Column.join (Column.join s8425 s8426) (Column.join s8427 (Column.join s8428 s8429))) (Column.join (Column.join s8430 (Column.join s8431 s8432)) (Column.join s8433 (Column.join s8434 s8435))))

theorem row0_14_1 : Row false 14 1 :=
  (Column.join (Column.join (Column.join s8436 (Column.join s8437 s8438)) (Column.join (Column.join s8439 s8440) (Column.join s8441 s8442))) (Column.join (Column.join s8443 (Column.join s8444 s8445)) (Column.join (Column.join s8446 s8447) (Column.join s8448 s8449))))

theorem row0_14_2 : Row false 14 2 :=
  (Column.join (Column.join (Column.join s8450 (Column.join s8451 s8452)) (Column.join (Column.join s8453 s8454) (Column.join s8455 s8456))) (Column.join (Column.join s8457 (Column.join s8458 s8459)) (Column.join (Column.join s8460 s8461) (Column.join s8462 s8463))))

theorem row0_14_3 : Row false 14 3 :=
  (Column.join (Column.join (Column.join s8464 (Column.join s8465 s8466)) (Column.join s8467 (Column.join s8468 s8469))) (Column.join (Column.join s8470 (Column.join s8471 s8472)) (Column.join (Column.join s8473 s8474) (Column.join s8475 s8476))))

theorem row0_14_4 : Row false 14 4 :=
  (Column.join (Column.join (Column.join s8477 (Column.join s8478 s8479)) (Column.join (Column.join s8480 s8481) (Column.join s8482 s8483))) (Column.join (Column.join (Column.join s8484 s8485) (Column.join s8486 s8487)) (Column.join (Column.join s8488 s8489) (Column.join s8490 s8491))))

theorem row0_14_5 : Row false 14 5 :=
  (Column.join (Column.join (Column.join s8492 (Column.join s8493 s8494)) (Column.join s8495 (Column.join s8496 s8497))) (Column.join (Column.join s8498 (Column.join s8499 s8500)) (Column.join (Column.join s8501 s8502) (Column.join s8503 s8504))))

theorem row0_14_6 : Row false 14 6 :=
  (Column.join (Column.join (Column.join (Column.join s8505 s8506) (Column.join s8507 s8508)) (Column.join (Column.join s8509 s8510) (Column.join s8511 s8512))) (Column.join (Column.join (Column.join s8513 s8514) (Column.join s8515 s8516)) (Column.join (Column.join s8517 s8518) (Column.join s8519 (Column.join s8520 s8521)))))

theorem row0_14_7 : Row false 14 7 :=
  (Column.join (Column.join (Column.join s8522 s8523) (Column.join s8524 (Column.join s8525 s8526))) (Column.join (Column.join s8527 (Column.join s8528 s8529)) (Column.join s8530 (Column.join s8531 s8532))))

theorem vert0_14 : Vertical false 14 15 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_14_0) (Horizontal.one row0_14_1)) (Horizontal.join (Horizontal.one row0_14_2) (Horizontal.one row0_14_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_14_4) (Horizontal.one row0_14_5)) (Horizontal.join (Horizontal.one row0_14_6) (Horizontal.one row0_14_7))))

theorem row0_15_0 : Row false 15 0 :=
  (Column.join (Column.join s8533 s8534) (Column.join s8535 s8536))

theorem row0_15_1 : Row false 15 1 :=
  (Column.join (Column.join (Column.join (Column.join s8537 (Column.join s8538 s8539)) (Column.join s8540 (Column.join s8541 s8542))) (Column.join (Column.join s8543 (Column.join s8544 s8545)) (Column.join s8546 (Column.join s8547 s8548)))) (Column.join (Column.join (Column.join s8549 (Column.join s8550 s8551)) (Column.join s8552 (Column.join s8553 s8554))) (Column.join (Column.join s8555 (Column.join s8556 s8557)) (Column.join s8558 (Column.join s8559 s8560)))))

theorem row0_15_2 : Row false 15 2 :=
  (Column.join (Column.join (Column.join (Column.join s8561 (Column.join s8562 s8563)) (Column.join s8564 (Column.join s8565 s8566))) (Column.join (Column.join s8567 (Column.join s8568 s8569)) (Column.join s8570 (Column.join s8571 s8572)))) (Column.join (Column.join (Column.join s8573 (Column.join s8574 s8575)) (Column.join s8576 (Column.join s8577 s8578))) (Column.join (Column.join s8579 (Column.join s8580 s8581)) (Column.join (Column.join s8582 s8583) (Column.join s8584 s8585)))))

theorem row0_15_3 : Row false 15 3 :=
  (Column.join (Column.join s8586 (Column.join s8587 s8588)) (Column.join s8589 (Column.join s8590 s8591)))

theorem row0_15_4 : Row false 15 4 :=
  (Column.join (Column.join (Column.join (Column.join s8592 (Column.join s8593 s8594)) (Column.join s8595 (Column.join s8596 s8597))) (Column.join (Column.join s8598 (Column.join s8599 s8600)) (Column.join s8601 (Column.join s8602 s8603)))) (Column.join (Column.join (Column.join s8604 (Column.join s8605 s8606)) (Column.join s8607 (Column.join s8608 s8609))) (Column.join (Column.join s8610 (Column.join s8611 s8612)) (Column.join (Column.join s8613 s8614) (Column.join s8615 s8616)))))

theorem row0_15_5 : Row false 15 5 :=
  (Column.join (Column.join (Column.join (Column.join s8617 s8618) (Column.join s8619 s8620)) (Column.join (Column.join s8621 s8622) (Column.join s8623 (Column.join s8624 s8625)))) (Column.join (Column.join (Column.join s8626 s8627) (Column.join s8628 (Column.join s8629 s8630))) (Column.join (Column.join s8631 s8632) (Column.join s8633 (Column.join s8634 s8635)))))

theorem row0_15_6 : Row false 15 6 :=
  (Column.join (Column.join s8636 (Column.join s8637 s8638)) (Column.join s8639 (Column.join s8640 s8641)))

theorem row0_15_7 : Row false 15 7 :=
  (Column.join (Column.join (Column.join (Column.join s8642 (Column.join s8643 s8644)) (Column.join s8645 (Column.join s8646 s8647))) (Column.join (Column.join s8648 (Column.join s8649 s8650)) (Column.join (Column.join s8651 s8652) (Column.join s8653 s8654)))) (Column.join (Column.join (Column.join s8655 (Column.join s8656 s8657)) (Column.join (Column.join s8658 s8659) (Column.join s8660 s8661))) (Column.join (Column.join s8662 (Column.join s8663 s8664)) (Column.join (Column.join s8665 s8666) (Column.join s8667 s8668)))))

theorem vert0_15 : Vertical false 15 16 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_15_0) (Horizontal.one row0_15_1)) (Horizontal.join (Horizontal.one row0_15_2) (Horizontal.one row0_15_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_15_4) (Horizontal.one row0_15_5)) (Horizontal.join (Horizontal.one row0_15_6) (Horizontal.one row0_15_7))))

theorem row0_16_0 : Row false 16 0 :=
  s8669

theorem row0_16_1 : Row false 16 1 :=
  (Column.join (Column.join (Column.join s8670 s8671) (Column.join s8672 s8673)) (Column.join (Column.join s8674 s8675) (Column.join s8676 (Column.join s8677 s8678))))

theorem row0_16_2 : Row false 16 2 :=
  s8679

theorem row0_16_3 : Row false 16 3 :=
  (Column.join (Column.join (Column.join s8680 s8681) (Column.join s8682 (Column.join s8683 s8684))) (Column.join (Column.join s8685 s8686) (Column.join s8687 (Column.join s8688 s8689))))

theorem row0_16_4 : Row false 16 4 :=
  s8690

theorem row0_16_5 : Row false 16 5 :=
  (Column.join (Column.join (Column.join s8691 s8692) (Column.join s8693 s8694)) (Column.join (Column.join s8695 s8696) (Column.join s8697 (Column.join s8698 s8699))))

theorem row0_16_6 : Row false 16 6 :=
  s8700

theorem row0_16_7 : Row false 16 7 :=
  (Column.join (Column.join (Column.join s8701 (Column.join s8702 s8703)) (Column.join s8704 (Column.join s8705 s8706))) (Column.join (Column.join s8707 (Column.join s8708 s8709)) (Column.join s8710 (Column.join s8711 s8712))))

theorem row0_16_8 : Row false 16 8 :=
  s8713

theorem vert0_16 : Vertical false 16 17 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_16_0) (Horizontal.one row0_16_1)) (Horizontal.join (Horizontal.one row0_16_2) (Horizontal.one row0_16_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_16_4) (Horizontal.one row0_16_5)) (Horizontal.join (Horizontal.one row0_16_6) (Horizontal.join (Horizontal.one row0_16_7) (Horizontal.one row0_16_8)))))

theorem row0_17_0 : Row false 17 0 :=
  (Column.join (Column.join (Column.join s8714 s8715) (Column.join s8716 s8717)) (Column.join (Column.join s8718 s8719) (Column.join s8720 (Column.join s8721 s8722))))

theorem row0_17_1 : Row false 17 1 :=
  (Column.join (Column.join (Column.join s8723 (Column.join s8724 s8725)) (Column.join s8726 (Column.join s8727 s8728))) (Column.join (Column.join s8729 (Column.join s8730 s8731)) (Column.join (Column.join s8732 s8733) (Column.join s8734 s8735))))

theorem row0_17_2 : Row false 17 2 :=
  (Column.join (Column.join (Column.join s8736 (Column.join s8737 s8738)) (Column.join (Column.join s8739 s8740) (Column.join s8741 s8742))) (Column.join (Column.join (Column.join s8743 s8744) (Column.join s8745 s8746)) (Column.join (Column.join s8747 s8748) (Column.join s8749 s8750))))

theorem row0_17_3 : Row false 17 3 :=
  (Column.join (Column.join (Column.join s8751 (Column.join s8752 s8753)) (Column.join s8754 (Column.join s8755 s8756))) (Column.join (Column.join s8757 (Column.join s8758 s8759)) (Column.join (Column.join s8760 s8761) (Column.join s8762 s8763))))

theorem row0_17_4 : Row false 17 4 :=
  (Column.join (Column.join (Column.join (Column.join s8764 s8765) (Column.join s8766 s8767)) (Column.join (Column.join s8768 s8769) (Column.join s8770 s8771))) (Column.join (Column.join (Column.join s8772 s8773) (Column.join s8774 s8775)) (Column.join (Column.join s8776 s8777) (Column.join s8778 s8779))))

theorem row0_17_5 : Row false 17 5 :=
  (Column.join (Column.join (Column.join s8780 (Column.join s8781 s8782)) (Column.join s8783 (Column.join s8784 s8785))) (Column.join (Column.join s8786 (Column.join s8787 s8788)) (Column.join (Column.join s8789 s8790) (Column.join s8791 s8792))))

theorem row0_17_6 : Row false 17 6 :=
  (Column.join (Column.join (Column.join s8793 (Column.join s8794 s8795)) (Column.join (Column.join s8796 s8797) (Column.join s8798 s8799))) (Column.join (Column.join s8800 (Column.join s8801 s8802)) (Column.join (Column.join s8803 s8804) (Column.join s8805 s8806))))

theorem row0_17_7 : Row false 17 7 :=
  (Column.join (Column.join (Column.join s8807 (Column.join s8808 s8809)) (Column.join s8810 (Column.join s8811 s8812))) (Column.join (Column.join s8813 (Column.join s8814 s8815)) (Column.join (Column.join s8816 s8817) (Column.join s8818 s8819))))

theorem row0_17_8 : Row false 17 8 :=
  (Column.join (Column.join (Column.join s8820 (Column.join s8821 s8822)) (Column.join s8823 (Column.join s8824 s8825))) (Column.join (Column.join s8826 (Column.join s8827 s8828)) (Column.join (Column.join s8829 s8830) (Column.join s8831 s8832))))

theorem vert0_17 : Vertical false 17 18 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_17_0) (Horizontal.one row0_17_1)) (Horizontal.join (Horizontal.one row0_17_2) (Horizontal.one row0_17_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_17_4) (Horizontal.one row0_17_5)) (Horizontal.join (Horizontal.one row0_17_6) (Horizontal.join (Horizontal.one row0_17_7) (Horizontal.one row0_17_8)))))

theorem row0_18_0 : Row false 18 0 :=
  s8833

theorem row0_18_1 : Row false 18 1 :=
  (Column.join (Column.join (Column.join s8834 s8835) (Column.join s8836 (Column.join s8837 s8838))) (Column.join (Column.join s8839 (Column.join s8840 s8841)) (Column.join s8842 (Column.join s8843 s8844))))

theorem row0_18_2 : Row false 18 2 :=
  (Column.join (Column.join (Column.join s8845 s8846) (Column.join s8847 (Column.join s8848 s8849))) (Column.join (Column.join s8850 (Column.join s8851 s8852)) (Column.join s8853 (Column.join s8854 s8855))))

theorem row0_18_3 : Row false 18 3 :=
  s8856

theorem row0_18_4 : Row false 18 4 :=
  (Column.join (Column.join (Column.join s8857 s8858) (Column.join s8859 (Column.join s8860 s8861))) (Column.join (Column.join s8862 (Column.join s8863 s8864)) (Column.join s8865 (Column.join s8866 s8867))))

theorem row0_18_5 : Row false 18 5 :=
  (Column.join (Column.join (Column.join s8868 s8869) (Column.join s8870 (Column.join s8871 s8872))) (Column.join (Column.join s8873 s8874) (Column.join s8875 (Column.join s8876 s8877))))

theorem row0_18_6 : Row false 18 6 :=
  s8878

theorem row0_18_7 : Row false 18 7 :=
  (Column.join (Column.join (Column.join s8879 s8880) (Column.join s8881 (Column.join s8882 s8883))) (Column.join (Column.join s8884 (Column.join s8885 s8886)) (Column.join s8887 (Column.join s8888 s8889))))

theorem row0_18_8 : Row false 18 8 :=
  (Column.join (Column.join (Column.join s8890 (Column.join s8891 s8892)) (Column.join (Column.join s8893 s8894) (Column.join s8895 s8896))) (Column.join (Column.join s8897 (Column.join s8898 s8899)) (Column.join (Column.join s8900 s8901) (Column.join s8902 s8903))))

theorem row0_18_9 : Row false 18 9 :=
  s8904

theorem vert0_18 : Vertical false 18 19 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_18_0) (Horizontal.one row0_18_1)) (Horizontal.join (Horizontal.one row0_18_2) (Horizontal.join (Horizontal.one row0_18_3) (Horizontal.one row0_18_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_18_5) (Horizontal.one row0_18_6)) (Horizontal.join (Horizontal.one row0_18_7) (Horizontal.join (Horizontal.one row0_18_8) (Horizontal.one row0_18_9)))))

theorem row0_19_0 : Row false 19 0 :=
  (Column.join (Column.join (Column.join s8905 s8906) (Column.join s8907 s8908)) (Column.join (Column.join s8909 s8910) (Column.join s8911 s8912)))

theorem row0_19_1 : Row false 19 1 :=
  (Column.join (Column.join (Column.join s8913 s8914) (Column.join s8915 (Column.join s8916 s8917))) (Column.join (Column.join s8918 s8919) (Column.join s8920 (Column.join s8921 s8922))))

theorem row0_19_2 : Row false 19 2 :=
  (Column.join (Column.join (Column.join s8923 s8924) (Column.join s8925 s8926)) (Column.join (Column.join s8927 s8928) (Column.join s8929 (Column.join s8930 s8931))))

theorem row0_19_3 : Row false 19 3 :=
  (Column.join (Column.join (Column.join s8932 s8933) (Column.join s8934 (Column.join s8935 s8936))) (Column.join (Column.join s8937 s8938) (Column.join s8939 (Column.join s8940 s8941))))

theorem row0_19_4 : Row false 19 4 :=
  (Column.join (Column.join (Column.join s8942 s8943) (Column.join s8944 (Column.join s8945 s8946))) (Column.join (Column.join s8947 s8948) (Column.join s8949 (Column.join s8950 s8951))))

theorem row0_19_5 : Row false 19 5 :=
  (Column.join (Column.join (Column.join s8952 s8953) (Column.join s8954 (Column.join s8955 s8956))) (Column.join (Column.join s8957 s8958) (Column.join s8959 (Column.join s8960 s8961))))

theorem row0_19_6 : Row false 19 6 :=
  (Column.join (Column.join (Column.join s8962 s8963) (Column.join s8964 (Column.join s8965 s8966))) (Column.join (Column.join s8967 s8968) (Column.join s8969 (Column.join s8970 s8971))))

theorem row0_19_7 : Row false 19 7 :=
  (Column.join (Column.join (Column.join s8972 s8973) (Column.join s8974 (Column.join s8975 s8976))) (Column.join (Column.join s8977 s8978) (Column.join s8979 (Column.join s8980 s8981))))

theorem row0_19_8 : Row false 19 8 :=
  (Column.join (Column.join (Column.join s8982 s8983) (Column.join s8984 (Column.join s8985 s8986))) (Column.join (Column.join s8987 (Column.join s8988 s8989)) (Column.join s8990 (Column.join s8991 s8992))))

theorem row0_19_9 : Row false 19 9 :=
  (Column.join (Column.join (Column.join s8993 (Column.join s8994 s8995)) (Column.join s8996 (Column.join s8997 s8998))) (Column.join (Column.join s8999 (Column.join s9000 s9001)) (Column.join s9002 (Column.join s9003 s9004))))

theorem vert0_19 : Vertical false 19 20 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_19_0) (Horizontal.one row0_19_1)) (Horizontal.join (Horizontal.one row0_19_2) (Horizontal.join (Horizontal.one row0_19_3) (Horizontal.one row0_19_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_19_5) (Horizontal.one row0_19_6)) (Horizontal.join (Horizontal.one row0_19_7) (Horizontal.join (Horizontal.one row0_19_8) (Horizontal.one row0_19_9)))))

theorem row0_20_0 : Row false 20 0 :=
  s9005

theorem row0_20_1 : Row false 20 1 :=
  (Column.join (Column.join s9006 s9007) (Column.join s9008 (Column.join s9009 s9010)))

theorem row0_20_2 : Row false 20 2 :=
  s9011

theorem row0_20_3 : Row false 20 3 :=
  (Column.join (Column.join s9012 (Column.join s9013 s9014)) (Column.join s9015 (Column.join s9016 s9017)))

theorem row0_20_4 : Row false 20 4 :=
  s9018

theorem row0_20_5 : Row false 20 5 :=
  (Column.join (Column.join s9019 s9020) (Column.join s9021 s9022))

theorem row0_20_6 : Row false 20 6 :=
  s9023

theorem row0_20_7 : Row false 20 7 :=
  (Column.join (Column.join s9024 (Column.join s9025 s9026)) (Column.join s9027 (Column.join s9028 s9029)))

theorem row0_20_8 : Row false 20 8 :=
  s9030

theorem row0_20_9 : Row false 20 9 :=
  (Column.join (Column.join s9031 (Column.join s9032 s9033)) (Column.join s9034 (Column.join s9035 s9036)))

theorem row0_20_10 : Row false 20 10 :=
  s9037

theorem vert0_20 : Vertical false 20 21 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_20_0) (Horizontal.one row0_20_1)) (Horizontal.join (Horizontal.one row0_20_2) (Horizontal.join (Horizontal.one row0_20_3) (Horizontal.one row0_20_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_20_5) (Horizontal.join (Horizontal.one row0_20_6) (Horizontal.one row0_20_7))) (Horizontal.join (Horizontal.one row0_20_8) (Horizontal.join (Horizontal.one row0_20_9) (Horizontal.one row0_20_10)))))

theorem row0_21_0 : Row false 21 0 :=
  (Column.join s9038 (Column.join s9039 s9040))

theorem row0_21_1 : Row false 21 1 :=
  (Column.join (Column.join (Column.join s9041 s9042) (Column.join s9043 (Column.join s9044 s9045))) (Column.join (Column.join s9046 s9047) (Column.join s9048 (Column.join s9049 s9050))))

theorem row0_21_2 : Row false 21 2 :=
  (Column.join (Column.join (Column.join s9051 s9052) (Column.join s9053 (Column.join s9054 s9055))) (Column.join (Column.join s9056 s9057) (Column.join s9058 (Column.join s9059 s9060))))

theorem row0_21_3 : Row false 21 3 :=
  (Column.join s9061 (Column.join s9062 s9063))

theorem row0_21_4 : Row false 21 4 :=
  (Column.join (Column.join (Column.join s9064 s9065) (Column.join s9066 (Column.join s9067 s9068))) (Column.join (Column.join s9069 (Column.join s9070 s9071)) (Column.join s9072 (Column.join s9073 s9074))))

theorem row0_21_5 : Row false 21 5 :=
  (Column.join (Column.join (Column.join s9075 s9076) (Column.join s9077 (Column.join s9078 s9079))) (Column.join (Column.join s9080 (Column.join s9081 s9082)) (Column.join s9083 (Column.join s9084 s9085))))

theorem row0_21_6 : Row false 21 6 :=
  (Column.join s9086 (Column.join s9087 s9088))

theorem row0_21_7 : Row false 21 7 :=
  (Column.join (Column.join (Column.join s9089 s9090) (Column.join s9091 (Column.join s9092 s9093))) (Column.join (Column.join s9094 s9095) (Column.join s9096 (Column.join s9097 s9098))))

theorem row0_21_8 : Row false 21 8 :=
  (Column.join (Column.join (Column.join s9099 (Column.join s9100 s9101)) (Column.join s9102 (Column.join s9103 s9104))) (Column.join (Column.join s9105 (Column.join s9106 s9107)) (Column.join s9108 (Column.join s9109 s9110))))

theorem row0_21_9 : Row false 21 9 :=
  (Column.join s9111 (Column.join s9112 s9113))

theorem row0_21_10 : Row false 21 10 :=
  (Column.join (Column.join (Column.join s9114 (Column.join s9115 s9116)) (Column.join s9117 (Column.join s9118 s9119))) (Column.join (Column.join s9120 (Column.join s9121 s9122)) (Column.join (Column.join s9123 s9124) (Column.join s9125 s9126))))

theorem vert0_21 : Vertical false 21 22 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_21_0) (Horizontal.one row0_21_1)) (Horizontal.join (Horizontal.one row0_21_2) (Horizontal.join (Horizontal.one row0_21_3) (Horizontal.one row0_21_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_21_5) (Horizontal.join (Horizontal.one row0_21_6) (Horizontal.one row0_21_7))) (Horizontal.join (Horizontal.one row0_21_8) (Horizontal.join (Horizontal.one row0_21_9) (Horizontal.one row0_21_10)))))

theorem row0_22_0 : Row false 22 0 :=
  (Column.join s9127 (Column.join s9128 s9129))

theorem row0_22_1 : Row false 22 1 :=
  (Column.join (Column.join s9130 s9131) (Column.join s9132 s9133))

theorem row0_22_2 : Row false 22 2 :=
  (Column.join (Column.join s9134 s9135) (Column.join s9136 (Column.join s9137 s9138)))

theorem row0_22_3 : Row false 22 3 :=
  (Column.join (Column.join s9139 s9140) (Column.join s9141 s9142))

theorem row0_22_4 : Row false 22 4 :=
  (Column.join (Column.join s9143 s9144) (Column.join s9145 s9146))

theorem row0_22_5 : Row false 22 5 :=
  (Column.join (Column.join s9147 s9148) (Column.join s9149 s9150))

theorem row0_22_6 : Row false 22 6 :=
  (Column.join (Column.join s9151 (Column.join s9152 s9153)) (Column.join s9154 (Column.join s9155 s9156)))

theorem row0_22_7 : Row false 22 7 :=
  (Column.join (Column.join s9157 s9158) (Column.join s9159 (Column.join s9160 s9161)))

theorem row0_22_8 : Row false 22 8 :=
  (Column.join (Column.join s9162 s9163) (Column.join s9164 (Column.join s9165 s9166)))

theorem row0_22_9 : Row false 22 9 :=
  (Column.join (Column.join s9167 s9168) (Column.join s9169 (Column.join s9170 s9171)))

theorem row0_22_10 : Row false 22 10 :=
  (Column.join (Column.join s9172 (Column.join s9173 s9174)) (Column.join s9175 (Column.join s9176 s9177)))

theorem row0_22_11 : Row false 22 11 :=
  (Column.join (Column.join s9178 s9179) (Column.join s9180 s9181))

theorem vert0_22 : Vertical false 22 23 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_22_0) (Horizontal.join (Horizontal.one row0_22_1) (Horizontal.one row0_22_2))) (Horizontal.join (Horizontal.one row0_22_3) (Horizontal.join (Horizontal.one row0_22_4) (Horizontal.one row0_22_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_22_6) (Horizontal.join (Horizontal.one row0_22_7) (Horizontal.one row0_22_8))) (Horizontal.join (Horizontal.one row0_22_9) (Horizontal.join (Horizontal.one row0_22_10) (Horizontal.one row0_22_11)))))

theorem row0_23_0 : Row false 23 0 :=
  (Column.join (Column.join s9182 s9183) (Column.join s9184 s9185))

theorem row0_23_1 : Row false 23 1 :=
  (Column.join (Column.join s9186 (Column.join s9187 s9188)) (Column.join s9189 (Column.join s9190 s9191)))

theorem row0_23_2 : Row false 23 2 :=
  (Column.join (Column.join s9192 s9193) (Column.join s9194 (Column.join s9195 s9196)))

theorem row0_23_3 : Row false 23 3 :=
  (Column.join (Column.join s9197 (Column.join s9198 s9199)) (Column.join s9200 (Column.join s9201 s9202)))

theorem row0_23_4 : Row false 23 4 :=
  (Column.join (Column.join s9203 s9204) (Column.join s9205 (Column.join s9206 s9207)))

theorem row0_23_5 : Row false 23 5 :=
  (Column.join (Column.join s9208 (Column.join s9209 s9210)) (Column.join s9211 (Column.join s9212 s9213)))

theorem row0_23_6 : Row false 23 6 :=
  (Column.join (Column.join s9214 (Column.join s9215 s9216)) (Column.join s9217 (Column.join s9218 s9219)))

theorem row0_23_7 : Row false 23 7 :=
  (Column.join (Column.join s9220 (Column.join s9221 s9222)) (Column.join s9223 (Column.join s9224 s9225)))

theorem row0_23_8 : Row false 23 8 :=
  (Column.join (Column.join s9226 (Column.join s9227 s9228)) (Column.join s9229 (Column.join s9230 s9231)))

theorem row0_23_9 : Row false 23 9 :=
  (Column.join (Column.join s9232 (Column.join s9233 s9234)) (Column.join (Column.join s9235 s9236) (Column.join s9237 s9238)))

theorem row0_23_10 : Row false 23 10 :=
  (Column.join (Column.join s9239 (Column.join s9240 s9241)) (Column.join (Column.join s9242 s9243) (Column.join s9244 s9245)))

theorem row0_23_11 : Row false 23 11 :=
  (Column.join (Column.join s9246 (Column.join s9247 s9248)) (Column.join (Column.join s9249 s9250) (Column.join s9251 s9252)))

theorem vert0_23 : Vertical false 23 24 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_23_0) (Horizontal.join (Horizontal.one row0_23_1) (Horizontal.one row0_23_2))) (Horizontal.join (Horizontal.one row0_23_3) (Horizontal.join (Horizontal.one row0_23_4) (Horizontal.one row0_23_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_23_6) (Horizontal.join (Horizontal.one row0_23_7) (Horizontal.one row0_23_8))) (Horizontal.join (Horizontal.one row0_23_9) (Horizontal.join (Horizontal.one row0_23_10) (Horizontal.one row0_23_11)))))

theorem row0_24_0 : Row false 24 0 :=
  s9253

theorem row0_24_1 : Row false 24 1 :=
  (Column.join (Column.join s9254 s9255) (Column.join s9256 s9257))

theorem row0_24_2 : Row false 24 2 :=
  s9258

theorem row0_24_3 : Row false 24 3 :=
  (Column.join s9259 s9260)

theorem row0_24_4 : Row false 24 4 :=
  s9261

theorem row0_24_5 : Row false 24 5 :=
  (Column.join (Column.join s9262 s9263) (Column.join s9264 (Column.join s9265 s9266)))

theorem row0_24_6 : Row false 24 6 :=
  s9267

theorem row0_24_7 : Row false 24 7 :=
  (Column.join (Column.join s9268 s9269) (Column.join s9270 (Column.join s9271 s9272)))

theorem row0_24_8 : Row false 24 8 :=
  s9273

theorem row0_24_9 : Row false 24 9 :=
  (Column.join s9274 s9275)

theorem row0_24_10 : Row false 24 10 :=
  s9276

theorem row0_24_11 : Row false 24 11 :=
  (Column.join (Column.join s9277 (Column.join s9278 s9279)) (Column.join s9280 (Column.join s9281 s9282)))

theorem row0_24_12 : Row false 24 12 :=
  s9283

theorem vert0_24 : Vertical false 24 25 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_24_0) (Horizontal.join (Horizontal.one row0_24_1) (Horizontal.one row0_24_2))) (Horizontal.join (Horizontal.one row0_24_3) (Horizontal.join (Horizontal.one row0_24_4) (Horizontal.one row0_24_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_24_6) (Horizontal.join (Horizontal.one row0_24_7) (Horizontal.one row0_24_8))) (Horizontal.join (Horizontal.join (Horizontal.one row0_24_9) (Horizontal.one row0_24_10)) (Horizontal.join (Horizontal.one row0_24_11) (Horizontal.one row0_24_12)))))

theorem row0_25_0 : Row false 25 0 :=
  s9284

theorem row0_25_1 : Row false 25 1 :=
  (Column.join (Column.join s9285 s9286) (Column.join s9287 (Column.join s9288 s9289)))

theorem row0_25_2 : Row false 25 2 :=
  (Column.join (Column.join s9290 s9291) (Column.join s9292 (Column.join s9293 s9294)))

theorem row0_25_3 : Row false 25 3 :=
  (Column.join (Column.join s9295 s9296) (Column.join s9297 s9298))

theorem row0_25_4 : Row false 25 4 :=
  (Column.join (Column.join s9299 s9300) (Column.join s9301 (Column.join s9302 s9303)))

theorem row0_25_5 : Row false 25 5 :=
  s9304

theorem row0_25_6 : Row false 25 6 :=
  (Column.join (Column.join s9305 s9306) (Column.join s9307 (Column.join s9308 s9309)))

theorem row0_25_7 : Row false 25 7 :=
  (Column.join (Column.join s9310 s9311) (Column.join s9312 (Column.join s9313 s9314)))

theorem row0_25_8 : Row false 25 8 :=
  (Column.join (Column.join s9315 s9316) (Column.join s9317 (Column.join s9318 s9319)))

theorem row0_25_9 : Row false 25 9 :=
  (Column.join (Column.join s9320 s9321) (Column.join s9322 (Column.join s9323 s9324)))

theorem row0_25_10 : Row false 25 10 :=
  s9325

theorem row0_25_11 : Row false 25 11 :=
  (Column.join (Column.join s9326 s9327) (Column.join s9328 (Column.join s9329 s9330)))

theorem row0_25_12 : Row false 25 12 :=
  (Column.join (Column.join s9331 (Column.join s9332 s9333)) (Column.join s9334 (Column.join s9335 s9336)))

theorem vert0_25 : Vertical false 25 26 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_25_0) (Horizontal.join (Horizontal.one row0_25_1) (Horizontal.one row0_25_2))) (Horizontal.join (Horizontal.one row0_25_3) (Horizontal.join (Horizontal.one row0_25_4) (Horizontal.one row0_25_5)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_25_6) (Horizontal.join (Horizontal.one row0_25_7) (Horizontal.one row0_25_8))) (Horizontal.join (Horizontal.join (Horizontal.one row0_25_9) (Horizontal.one row0_25_10)) (Horizontal.join (Horizontal.one row0_25_11) (Horizontal.one row0_25_12)))))

theorem row0_26_0 : Row false 26 0 :=
  (Column.join s9337 s9338)

theorem row0_26_1 : Row false 26 1 :=
  (Column.join s9339 s9340)

theorem row0_26_2 : Row false 26 2 :=
  (Column.join s9341 (Column.join s9342 s9343))

theorem row0_26_3 : Row false 26 3 :=
  (Column.join s9344 s9345)

theorem row0_26_4 : Row false 26 4 :=
  (Column.join s9346 (Column.join s9347 s9348))

theorem row0_26_5 : Row false 26 5 :=
  (Column.join s9349 s9350)

theorem row0_26_6 : Row false 26 6 :=
  (Column.join s9351 (Column.join s9352 s9353))

theorem row0_26_7 : Row false 26 7 :=
  (Column.join s9354 (Column.join s9355 s9356))

theorem row0_26_8 : Row false 26 8 :=
  (Column.join s9357 (Column.join s9358 s9359))

theorem row0_26_9 : Row false 26 9 :=
  (Column.join s9360 (Column.join s9361 s9362))

theorem row0_26_10 : Row false 26 10 :=
  (Column.join (Column.join s9363 s9364) (Column.join s9365 s9366))

theorem row0_26_11 : Row false 26 11 :=
  (Column.join s9367 (Column.join s9368 s9369))

theorem row0_26_12 : Row false 26 12 :=
  (Column.join (Column.join s9370 s9371) (Column.join s9372 s9373))

theorem row0_26_13 : Row false 26 13 :=
  (Column.join s9374 s9375)

theorem vert0_26 : Vertical false 26 27 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_26_0) (Horizontal.join (Horizontal.one row0_26_1) (Horizontal.one row0_26_2))) (Horizontal.join (Horizontal.join (Horizontal.one row0_26_3) (Horizontal.one row0_26_4)) (Horizontal.join (Horizontal.one row0_26_5) (Horizontal.one row0_26_6)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_26_7) (Horizontal.join (Horizontal.one row0_26_8) (Horizontal.one row0_26_9))) (Horizontal.join (Horizontal.join (Horizontal.one row0_26_10) (Horizontal.one row0_26_11)) (Horizontal.join (Horizontal.one row0_26_12) (Horizontal.one row0_26_13)))))

theorem row0_27_0 : Row false 27 0 :=
  s9376

theorem row0_27_1 : Row false 27 1 :=
  (Column.join (Column.join s9377 s9378) (Column.join s9379 (Column.join s9380 s9381)))

theorem row0_27_2 : Row false 27 2 :=
  (Column.join (Column.join s9382 s9383) (Column.join s9384 s9385))

theorem row0_27_3 : Row false 27 3 :=
  s9386

theorem row0_27_4 : Row false 27 4 :=
  (Column.join (Column.join s9387 s9388) (Column.join s9389 (Column.join s9390 s9391)))

theorem row0_27_5 : Row false 27 5 :=
  (Column.join (Column.join s9392 s9393) (Column.join s9394 (Column.join s9395 s9396)))

theorem row0_27_6 : Row false 27 6 :=
  s9397

theorem row0_27_7 : Row false 27 7 :=
  (Column.join (Column.join s9398 s9399) (Column.join s9400 (Column.join s9401 s9402)))

theorem row0_27_8 : Row false 27 8 :=
  (Column.join (Column.join s9403 s9404) (Column.join s9405 (Column.join s9406 s9407)))

theorem row0_27_9 : Row false 27 9 :=
  s9408

theorem row0_27_10 : Row false 27 10 :=
  (Column.join (Column.join s9409 s9410) (Column.join s9411 (Column.join s9412 s9413)))

theorem row0_27_11 : Row false 27 11 :=
  (Column.join (Column.join s9414 (Column.join s9415 s9416)) (Column.join s9417 (Column.join s9418 s9419)))

theorem row0_27_12 : Row false 27 12 :=
  s9420

theorem row0_27_13 : Row false 27 13 :=
  (Column.join (Column.join s9421 (Column.join s9422 s9423)) (Column.join s9424 (Column.join s9425 s9426)))

theorem vert0_27 : Vertical false 27 28 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_27_0) (Horizontal.join (Horizontal.one row0_27_1) (Horizontal.one row0_27_2))) (Horizontal.join (Horizontal.join (Horizontal.one row0_27_3) (Horizontal.one row0_27_4)) (Horizontal.join (Horizontal.one row0_27_5) (Horizontal.one row0_27_6)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_27_7) (Horizontal.join (Horizontal.one row0_27_8) (Horizontal.one row0_27_9))) (Horizontal.join (Horizontal.join (Horizontal.one row0_27_10) (Horizontal.one row0_27_11)) (Horizontal.join (Horizontal.one row0_27_12) (Horizontal.one row0_27_13)))))

theorem row0_28_0 : Row false 28 0 :=
  s9427

theorem row0_28_1 : Row false 28 1 :=
  (Column.join s9428 s9429)

theorem row0_28_2 : Row false 28 2 :=
  s9430

theorem row0_28_3 : Row false 28 3 :=
  (Column.join s9431 s9432)

theorem row0_28_4 : Row false 28 4 :=
  s9433

theorem row0_28_5 : Row false 28 5 :=
  (Column.join s9434 s9435)

theorem row0_28_6 : Row false 28 6 :=
  s9436

theorem row0_28_7 : Row false 28 7 :=
  (Column.join s9437 s9438)

theorem row0_28_8 : Row false 28 8 :=
  s9439

theorem row0_28_9 : Row false 28 9 :=
  (Column.join s9440 (Column.join s9441 s9442))

theorem row0_28_10 : Row false 28 10 :=
  s9443

theorem row0_28_11 : Row false 28 11 :=
  (Column.join s9444 (Column.join s9445 s9446))

theorem row0_28_12 : Row false 28 12 :=
  s9447

theorem row0_28_13 : Row false 28 13 :=
  (Column.join s9448 (Column.join s9449 s9450))

theorem row0_28_14 : Row false 28 14 :=
  s9451

theorem vert0_28 : Vertical false 28 29 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_28_0) (Horizontal.join (Horizontal.one row0_28_1) (Horizontal.one row0_28_2))) (Horizontal.join (Horizontal.join (Horizontal.one row0_28_3) (Horizontal.one row0_28_4)) (Horizontal.join (Horizontal.one row0_28_5) (Horizontal.one row0_28_6)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_28_7) (Horizontal.one row0_28_8)) (Horizontal.join (Horizontal.one row0_28_9) (Horizontal.one row0_28_10))) (Horizontal.join (Horizontal.join (Horizontal.one row0_28_11) (Horizontal.one row0_28_12)) (Horizontal.join (Horizontal.one row0_28_13) (Horizontal.one row0_28_14)))))

theorem row0_29_0 : Row false 29 0 :=
  (Column.join s9452 s9453)

theorem row0_29_1 : Row false 29 1 :=
  (Column.join s9454 (Column.join s9455 s9456))

theorem row0_29_2 : Row false 29 2 :=
  (Column.join s9457 (Column.join s9458 s9459))

theorem row0_29_3 : Row false 29 3 :=
  (Column.join s9460 (Column.join s9461 s9462))

theorem row0_29_4 : Row false 29 4 :=
  (Column.join s9463 (Column.join s9464 s9465))

theorem row0_29_5 : Row false 29 5 :=
  (Column.join s9466 s9467)

theorem row0_29_6 : Row false 29 6 :=
  (Column.join s9468 (Column.join s9469 s9470))

theorem row0_29_7 : Row false 29 7 :=
  (Column.join s9471 (Column.join s9472 s9473))

theorem row0_29_8 : Row false 29 8 :=
  (Column.join s9474 (Column.join s9475 s9476))

theorem row0_29_9 : Row false 29 9 :=
  (Column.join s9477 (Column.join s9478 s9479))

theorem row0_29_10 : Row false 29 10 :=
  (Column.join (Column.join s9480 s9481) (Column.join s9482 s9483))

theorem row0_29_11 : Row false 29 11 :=
  (Column.join s9484 (Column.join s9485 s9486))

theorem row0_29_12 : Row false 29 12 :=
  (Column.join (Column.join s9487 s9488) (Column.join s9489 s9490))

theorem row0_29_13 : Row false 29 13 :=
  (Column.join s9491 (Column.join s9492 s9493))

theorem row0_29_14 : Row false 29 14 :=
  (Column.join (Column.join s9494 s9495) (Column.join s9496 s9497))

theorem vert0_29 : Vertical false 29 30 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_29_0) (Horizontal.join (Horizontal.one row0_29_1) (Horizontal.one row0_29_2))) (Horizontal.join (Horizontal.join (Horizontal.one row0_29_3) (Horizontal.one row0_29_4)) (Horizontal.join (Horizontal.one row0_29_5) (Horizontal.one row0_29_6)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_29_7) (Horizontal.one row0_29_8)) (Horizontal.join (Horizontal.one row0_29_9) (Horizontal.one row0_29_10))) (Horizontal.join (Horizontal.join (Horizontal.one row0_29_11) (Horizontal.one row0_29_12)) (Horizontal.join (Horizontal.one row0_29_13) (Horizontal.one row0_29_14)))))

theorem row0_30_0 : Row false 30 0 :=
  s9498

theorem row0_30_1 : Row false 30 1 :=
  (Column.join s9499 s9500)

theorem row0_30_2 : Row false 30 2 :=
  (Column.join s9501 (Column.join s9502 s9503))

theorem row0_30_3 : Row false 30 3 :=
  s9504

theorem row0_30_4 : Row false 30 4 :=
  (Column.join s9505 s9506)

theorem row0_30_5 : Row false 30 5 :=
  (Column.join s9507 s9508)

theorem row0_30_6 : Row false 30 6 :=
  s9509

theorem row0_30_7 : Row false 30 7 :=
  (Column.join s9510 s9511)

theorem row0_30_8 : Row false 30 8 :=
  (Column.join s9512 (Column.join s9513 s9514))

theorem row0_30_9 : Row false 30 9 :=
  s9515

theorem row0_30_10 : Row false 30 10 :=
  (Column.join s9516 s9517)

theorem row0_30_11 : Row false 30 11 :=
  (Column.join s9518 (Column.join s9519 s9520))

theorem row0_30_12 : Row false 30 12 :=
  s9521

theorem row0_30_13 : Row false 30 13 :=
  (Column.join s9522 (Column.join s9523 s9524))

theorem row0_30_14 : Row false 30 14 :=
  (Column.join s9525 (Column.join s9526 s9527))

theorem row0_30_15 : Row false 30 15 :=
  s9528

theorem vert0_30 : Vertical false 30 31 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_30_0) (Horizontal.one row0_30_1)) (Horizontal.join (Horizontal.one row0_30_2) (Horizontal.one row0_30_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_30_4) (Horizontal.one row0_30_5)) (Horizontal.join (Horizontal.one row0_30_6) (Horizontal.one row0_30_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_30_8) (Horizontal.one row0_30_9)) (Horizontal.join (Horizontal.one row0_30_10) (Horizontal.one row0_30_11))) (Horizontal.join (Horizontal.join (Horizontal.one row0_30_12) (Horizontal.one row0_30_13)) (Horizontal.join (Horizontal.one row0_30_14) (Horizontal.one row0_30_15)))))

theorem row0_31_0 : Row false 31 0 :=
  (Column.join s9529 s9530)

theorem row0_31_1 : Row false 31 1 :=
  (Column.join s9531 s9532)

theorem row0_31_2 : Row false 31 2 :=
  (Column.join s9533 s9534)

theorem row0_31_3 : Row false 31 3 :=
  (Column.join s9535 s9536)

theorem row0_31_4 : Row false 31 4 :=
  (Column.join s9537 s9538)

theorem row0_31_5 : Row false 31 5 :=
  (Column.join s9539 s9540)

theorem row0_31_6 : Row false 31 6 :=
  (Column.join s9541 s9542)

theorem row0_31_7 : Row false 31 7 :=
  (Column.join s9543 s9544)

theorem row0_31_8 : Row false 31 8 :=
  (Column.join s9545 s9546)

theorem row0_31_9 : Row false 31 9 :=
  (Column.join s9547 (Column.join s9548 s9549))

theorem row0_31_10 : Row false 31 10 :=
  (Column.join s9550 s9551)

theorem row0_31_11 : Row false 31 11 :=
  (Column.join s9552 s9553)

theorem row0_31_12 : Row false 31 12 :=
  (Column.join s9554 (Column.join s9555 s9556))

theorem row0_31_13 : Row false 31 13 :=
  (Column.join s9557 (Column.join s9558 s9559))

theorem row0_31_14 : Row false 31 14 :=
  (Column.join s9560 (Column.join s9561 s9562))

theorem row0_31_15 : Row false 31 15 :=
  (Column.join s9563 (Column.join s9564 s9565))

theorem vert0_31 : Vertical false 31 32 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_31_0) (Horizontal.one row0_31_1)) (Horizontal.join (Horizontal.one row0_31_2) (Horizontal.one row0_31_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_31_4) (Horizontal.one row0_31_5)) (Horizontal.join (Horizontal.one row0_31_6) (Horizontal.one row0_31_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_31_8) (Horizontal.one row0_31_9)) (Horizontal.join (Horizontal.one row0_31_10) (Horizontal.one row0_31_11))) (Horizontal.join (Horizontal.join (Horizontal.one row0_31_12) (Horizontal.one row0_31_13)) (Horizontal.join (Horizontal.one row0_31_14) (Horizontal.one row0_31_15)))))

theorem row0_32_0 : Row false 32 0 :=
  s9566

theorem row0_32_1 : Row false 32 1 :=
  s9567

theorem row0_32_2 : Row false 32 2 :=
  s9568

theorem row0_32_3 : Row false 32 3 :=
  s9569

theorem row0_32_4 : Row false 32 4 :=
  s9570

theorem row0_32_5 : Row false 32 5 :=
  s9571

theorem row0_32_6 : Row false 32 6 :=
  s9572

theorem row0_32_7 : Row false 32 7 :=
  s9573

theorem row0_32_8 : Row false 32 8 :=
  s9574

theorem row0_32_9 : Row false 32 9 :=
  s9575

theorem row0_32_10 : Row false 32 10 :=
  s9576

theorem row0_32_11 : Row false 32 11 :=
  s9577

theorem row0_32_12 : Row false 32 12 :=
  s9578

theorem row0_32_13 : Row false 32 13 :=
  (Column.join s9579 s9580)

theorem row0_32_14 : Row false 32 14 :=
  s9581

theorem row0_32_15 : Row false 32 15 :=
  (Column.join s9582 s9583)

theorem row0_32_16 : Row false 32 16 :=
  s9584

theorem vert0_32 : Vertical false 32 33 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_32_0) (Horizontal.one row0_32_1)) (Horizontal.join (Horizontal.one row0_32_2) (Horizontal.one row0_32_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_32_4) (Horizontal.one row0_32_5)) (Horizontal.join (Horizontal.one row0_32_6) (Horizontal.one row0_32_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_32_8) (Horizontal.one row0_32_9)) (Horizontal.join (Horizontal.one row0_32_10) (Horizontal.one row0_32_11))) (Horizontal.join (Horizontal.join (Horizontal.one row0_32_12) (Horizontal.one row0_32_13)) (Horizontal.join (Horizontal.one row0_32_14) (Horizontal.join (Horizontal.one row0_32_15) (Horizontal.one row0_32_16))))))

theorem row0_33_0 : Row false 33 0 :=
  s9585

theorem row0_33_1 : Row false 33 1 :=
  (Column.join s9586 s9587)

theorem row0_33_2 : Row false 33 2 :=
  (Column.join s9588 s9589)

theorem row0_33_3 : Row false 33 3 :=
  s9590

theorem row0_33_4 : Row false 33 4 :=
  (Column.join s9591 s9592)

theorem row0_33_5 : Row false 33 5 :=
  (Column.join s9593 s9594)

theorem row0_33_6 : Row false 33 6 :=
  s9595

theorem row0_33_7 : Row false 33 7 :=
  (Column.join s9596 s9597)

theorem row0_33_8 : Row false 33 8 :=
  (Column.join s9598 s9599)

theorem row0_33_9 : Row false 33 9 :=
  s9600

theorem row0_33_10 : Row false 33 10 :=
  (Column.join s9601 (Column.join s9602 s9603))

theorem row0_33_11 : Row false 33 11 :=
  (Column.join s9604 s9605)

theorem row0_33_12 : Row false 33 12 :=
  s9606

theorem row0_33_13 : Row false 33 13 :=
  (Column.join s9607 (Column.join s9608 s9609))

theorem row0_33_14 : Row false 33 14 :=
  (Column.join s9610 s9611)

theorem row0_33_15 : Row false 33 15 :=
  s9612

theorem row0_33_16 : Row false 33 16 :=
  (Column.join s9613 (Column.join s9614 s9615))

theorem vert0_33 : Vertical false 33 34 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_33_0) (Horizontal.one row0_33_1)) (Horizontal.join (Horizontal.one row0_33_2) (Horizontal.one row0_33_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_33_4) (Horizontal.one row0_33_5)) (Horizontal.join (Horizontal.one row0_33_6) (Horizontal.one row0_33_7)))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_33_8) (Horizontal.one row0_33_9)) (Horizontal.join (Horizontal.one row0_33_10) (Horizontal.one row0_33_11))) (Horizontal.join (Horizontal.join (Horizontal.one row0_33_12) (Horizontal.one row0_33_13)) (Horizontal.join (Horizontal.one row0_33_14) (Horizontal.join (Horizontal.one row0_33_15) (Horizontal.one row0_33_16))))))

theorem row0_34_0 : Row false 34 0 :=
  s9616

theorem row0_34_1 : Row false 34 1 :=
  s9617

theorem row0_34_2 : Row false 34 2 :=
  s9618

theorem row0_34_3 : Row false 34 3 :=
  s9619

theorem row0_34_4 : Row false 34 4 :=
  s9620

theorem row0_34_5 : Row false 34 5 :=
  s9621

theorem row0_34_6 : Row false 34 6 :=
  s9622

theorem row0_34_7 : Row false 34 7 :=
  s9623

theorem row0_34_8 : Row false 34 8 :=
  s9624

theorem row0_34_9 : Row false 34 9 :=
  s9625

theorem row0_34_10 : Row false 34 10 :=
  s9626

theorem row0_34_11 : Row false 34 11 :=
  s9627

theorem row0_34_12 : Row false 34 12 :=
  s9628

theorem row0_34_13 : Row false 34 13 :=
  s9629

theorem row0_34_14 : Row false 34 14 :=
  s9630

theorem row0_34_15 : Row false 34 15 :=
  (Column.join s9631 s9632)

theorem row0_34_16 : Row false 34 16 :=
  s9633

theorem row0_34_17 : Row false 34 17 :=
  s9634

theorem vert0_34 : Vertical false 34 35 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_34_0) (Horizontal.one row0_34_1)) (Horizontal.join (Horizontal.one row0_34_2) (Horizontal.one row0_34_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_34_4) (Horizontal.one row0_34_5)) (Horizontal.join (Horizontal.one row0_34_6) (Horizontal.join (Horizontal.one row0_34_7) (Horizontal.one row0_34_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_34_9) (Horizontal.one row0_34_10)) (Horizontal.join (Horizontal.one row0_34_11) (Horizontal.one row0_34_12))) (Horizontal.join (Horizontal.join (Horizontal.one row0_34_13) (Horizontal.one row0_34_14)) (Horizontal.join (Horizontal.one row0_34_15) (Horizontal.join (Horizontal.one row0_34_16) (Horizontal.one row0_34_17))))))

theorem row0_35_0 : Row false 35 0 :=
  s9635

theorem row0_35_1 : Row false 35 1 :=
  s9636

theorem row0_35_2 : Row false 35 2 :=
  s9637

theorem row0_35_3 : Row false 35 3 :=
  s9638

theorem row0_35_4 : Row false 35 4 :=
  s9639

theorem row0_35_5 : Row false 35 5 :=
  s9640

theorem row0_35_6 : Row false 35 6 :=
  s9641

theorem row0_35_7 : Row false 35 7 :=
  s9642

theorem row0_35_8 : Row false 35 8 :=
  s9643

theorem row0_35_9 : Row false 35 9 :=
  s9644

theorem row0_35_10 : Row false 35 10 :=
  s9645

theorem row0_35_11 : Row false 35 11 :=
  s9646

theorem row0_35_12 : Row false 35 12 :=
  (Column.join s9647 s9648)

theorem row0_35_13 : Row false 35 13 :=
  (Column.join s9649 s9650)

theorem row0_35_14 : Row false 35 14 :=
  s9651

theorem row0_35_15 : Row false 35 15 :=
  s9652

theorem row0_35_16 : Row false 35 16 :=
  (Column.join s9653 s9654)

theorem row0_35_17 : Row false 35 17 :=
  (Column.join s9655 s9656)

theorem vert0_35 : Vertical false 35 36 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_35_0) (Horizontal.one row0_35_1)) (Horizontal.join (Horizontal.one row0_35_2) (Horizontal.one row0_35_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_35_4) (Horizontal.one row0_35_5)) (Horizontal.join (Horizontal.one row0_35_6) (Horizontal.join (Horizontal.one row0_35_7) (Horizontal.one row0_35_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_35_9) (Horizontal.one row0_35_10)) (Horizontal.join (Horizontal.one row0_35_11) (Horizontal.one row0_35_12))) (Horizontal.join (Horizontal.join (Horizontal.one row0_35_13) (Horizontal.one row0_35_14)) (Horizontal.join (Horizontal.one row0_35_15) (Horizontal.join (Horizontal.one row0_35_16) (Horizontal.one row0_35_17))))))

theorem row0_36_0 : Row false 36 0 :=
  s9657

theorem row0_36_1 : Row false 36 1 :=
  s9658

theorem row0_36_2 : Row false 36 2 :=
  s9659

theorem row0_36_3 : Row false 36 3 :=
  s9660

theorem row0_36_4 : Row false 36 4 :=
  s9661

theorem row0_36_5 : Row false 36 5 :=
  s9662

theorem row0_36_6 : Row false 36 6 :=
  s9663

theorem row0_36_7 : Row false 36 7 :=
  s9664

theorem row0_36_8 : Row false 36 8 :=
  s9665

theorem row0_36_9 : Row false 36 9 :=
  s9666

theorem row0_36_10 : Row false 36 10 :=
  s9667

theorem row0_36_11 : Row false 36 11 :=
  s9668

theorem row0_36_12 : Row false 36 12 :=
  s9669

theorem row0_36_13 : Row false 36 13 :=
  s9670

theorem row0_36_14 : Row false 36 14 :=
  s9671

theorem row0_36_15 : Row false 36 15 :=
  s9672

theorem row0_36_16 : Row false 36 16 :=
  s9673

theorem row0_36_17 : Row false 36 17 :=
  s9674

theorem row0_36_18 : Row false 36 18 :=
  s9675

theorem vert0_36 : Vertical false 36 37 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_36_0) (Horizontal.one row0_36_1)) (Horizontal.join (Horizontal.one row0_36_2) (Horizontal.one row0_36_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_36_4) (Horizontal.one row0_36_5)) (Horizontal.join (Horizontal.one row0_36_6) (Horizontal.join (Horizontal.one row0_36_7) (Horizontal.one row0_36_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_36_9) (Horizontal.one row0_36_10)) (Horizontal.join (Horizontal.one row0_36_11) (Horizontal.join (Horizontal.one row0_36_12) (Horizontal.one row0_36_13)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_36_14) (Horizontal.one row0_36_15)) (Horizontal.join (Horizontal.one row0_36_16) (Horizontal.join (Horizontal.one row0_36_17) (Horizontal.one row0_36_18))))))

theorem row0_37_0 : Row false 37 0 :=
  s9676

theorem row0_37_1 : Row false 37 1 :=
  s9677

theorem row0_37_2 : Row false 37 2 :=
  s9678

theorem row0_37_3 : Row false 37 3 :=
  s9679

theorem row0_37_4 : Row false 37 4 :=
  s9680

theorem row0_37_5 : Row false 37 5 :=
  s9681

theorem row0_37_6 : Row false 37 6 :=
  s9682

theorem row0_37_7 : Row false 37 7 :=
  s9683

theorem row0_37_8 : Row false 37 8 :=
  s9684

theorem row0_37_9 : Row false 37 9 :=
  s9685

theorem row0_37_10 : Row false 37 10 :=
  s9686

theorem row0_37_11 : Row false 37 11 :=
  s9687

theorem row0_37_12 : Row false 37 12 :=
  s9688

theorem row0_37_13 : Row false 37 13 :=
  s9689

theorem row0_37_14 : Row false 37 14 :=
  s9690

theorem row0_37_15 : Row false 37 15 :=
  s9691

theorem row0_37_16 : Row false 37 16 :=
  s9692

theorem row0_37_17 : Row false 37 17 :=
  s9693

theorem row0_37_18 : Row false 37 18 :=
  (Column.join s9694 s9695)

theorem vert0_37 : Vertical false 37 38 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_37_0) (Horizontal.one row0_37_1)) (Horizontal.join (Horizontal.one row0_37_2) (Horizontal.one row0_37_3))) (Horizontal.join (Horizontal.join (Horizontal.one row0_37_4) (Horizontal.one row0_37_5)) (Horizontal.join (Horizontal.one row0_37_6) (Horizontal.join (Horizontal.one row0_37_7) (Horizontal.one row0_37_8))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_37_9) (Horizontal.one row0_37_10)) (Horizontal.join (Horizontal.one row0_37_11) (Horizontal.join (Horizontal.one row0_37_12) (Horizontal.one row0_37_13)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_37_14) (Horizontal.one row0_37_15)) (Horizontal.join (Horizontal.one row0_37_16) (Horizontal.join (Horizontal.one row0_37_17) (Horizontal.one row0_37_18))))))

theorem row0_38_0 : Row false 38 0 :=
  s9696

theorem row0_38_1 : Row false 38 1 :=
  s9697

theorem row0_38_2 : Row false 38 2 :=
  s9698

theorem row0_38_3 : Row false 38 3 :=
  s9699

theorem row0_38_4 : Row false 38 4 :=
  s9700

theorem row0_38_5 : Row false 38 5 :=
  s9701

theorem row0_38_6 : Row false 38 6 :=
  s9702

theorem row0_38_7 : Row false 38 7 :=
  s9703

theorem row0_38_8 : Row false 38 8 :=
  s9704

theorem row0_38_9 : Row false 38 9 :=
  s9705

theorem row0_38_10 : Row false 38 10 :=
  s9706

theorem row0_38_11 : Row false 38 11 :=
  s9707

theorem row0_38_12 : Row false 38 12 :=
  s9708

theorem row0_38_13 : Row false 38 13 :=
  s9709

theorem row0_38_14 : Row false 38 14 :=
  s9710

theorem row0_38_15 : Row false 38 15 :=
  s9711

theorem row0_38_16 : Row false 38 16 :=
  s9712

theorem row0_38_17 : Row false 38 17 :=
  s9713

theorem row0_38_18 : Row false 38 18 :=
  s9714

theorem row0_38_19 : Row false 38 19 :=
  s9715

theorem vert0_38 : Vertical false 38 39 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_38_0) (Horizontal.one row0_38_1)) (Horizontal.join (Horizontal.one row0_38_2) (Horizontal.join (Horizontal.one row0_38_3) (Horizontal.one row0_38_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_38_5) (Horizontal.one row0_38_6)) (Horizontal.join (Horizontal.one row0_38_7) (Horizontal.join (Horizontal.one row0_38_8) (Horizontal.one row0_38_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_38_10) (Horizontal.one row0_38_11)) (Horizontal.join (Horizontal.one row0_38_12) (Horizontal.join (Horizontal.one row0_38_13) (Horizontal.one row0_38_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_38_15) (Horizontal.one row0_38_16)) (Horizontal.join (Horizontal.one row0_38_17) (Horizontal.join (Horizontal.one row0_38_18) (Horizontal.one row0_38_19))))))

theorem row0_39_0 : Row false 39 0 :=
  s9716

theorem row0_39_1 : Row false 39 1 :=
  s9717

theorem row0_39_2 : Row false 39 2 :=
  s9718

theorem row0_39_3 : Row false 39 3 :=
  s9719

theorem row0_39_4 : Row false 39 4 :=
  s9720

theorem row0_39_5 : Row false 39 5 :=
  s9721

theorem row0_39_6 : Row false 39 6 :=
  s9722

theorem row0_39_7 : Row false 39 7 :=
  s9723

theorem row0_39_8 : Row false 39 8 :=
  s9724

theorem row0_39_9 : Row false 39 9 :=
  s9725

theorem row0_39_10 : Row false 39 10 :=
  s9726

theorem row0_39_11 : Row false 39 11 :=
  s9727

theorem row0_39_12 : Row false 39 12 :=
  s9728

theorem row0_39_13 : Row false 39 13 :=
  s9729

theorem row0_39_14 : Row false 39 14 :=
  s9730

theorem row0_39_15 : Row false 39 15 :=
  s9731

theorem row0_39_16 : Row false 39 16 :=
  s9732

theorem row0_39_17 : Row false 39 17 :=
  s9733

theorem row0_39_18 : Row false 39 18 :=
  s9734

theorem row0_39_19 : Row false 39 19 :=
  s9735

theorem vert0_39 : Vertical false 39 40 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_39_0) (Horizontal.one row0_39_1)) (Horizontal.join (Horizontal.one row0_39_2) (Horizontal.join (Horizontal.one row0_39_3) (Horizontal.one row0_39_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_39_5) (Horizontal.one row0_39_6)) (Horizontal.join (Horizontal.one row0_39_7) (Horizontal.join (Horizontal.one row0_39_8) (Horizontal.one row0_39_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_39_10) (Horizontal.one row0_39_11)) (Horizontal.join (Horizontal.one row0_39_12) (Horizontal.join (Horizontal.one row0_39_13) (Horizontal.one row0_39_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_39_15) (Horizontal.one row0_39_16)) (Horizontal.join (Horizontal.one row0_39_17) (Horizontal.join (Horizontal.one row0_39_18) (Horizontal.one row0_39_19))))))

theorem row0_40_0 : Row false 40 0 :=
  s9736

theorem row0_40_1 : Row false 40 1 :=
  s9737

theorem row0_40_2 : Row false 40 2 :=
  s9738

theorem row0_40_3 : Row false 40 3 :=
  s9739

theorem row0_40_4 : Row false 40 4 :=
  s9740

theorem row0_40_5 : Row false 40 5 :=
  s9741

theorem row0_40_6 : Row false 40 6 :=
  s9742

theorem row0_40_7 : Row false 40 7 :=
  s9743

theorem row0_40_8 : Row false 40 8 :=
  s9744

theorem row0_40_9 : Row false 40 9 :=
  s9745

theorem row0_40_10 : Row false 40 10 :=
  s9746

theorem row0_40_11 : Row false 40 11 :=
  s9747

theorem row0_40_12 : Row false 40 12 :=
  s9748

theorem row0_40_13 : Row false 40 13 :=
  s9749

theorem row0_40_14 : Row false 40 14 :=
  s9750

theorem row0_40_15 : Row false 40 15 :=
  s9751

theorem row0_40_16 : Row false 40 16 :=
  s9752

theorem row0_40_17 : Row false 40 17 :=
  s9753

theorem row0_40_18 : Row false 40 18 :=
  s9754

theorem row0_40_19 : Row false 40 19 :=
  s9755

theorem row0_40_20 : Row false 40 20 :=
  s9756

theorem vert0_40 : Vertical false 40 41 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_40_0) (Horizontal.one row0_40_1)) (Horizontal.join (Horizontal.one row0_40_2) (Horizontal.join (Horizontal.one row0_40_3) (Horizontal.one row0_40_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_40_5) (Horizontal.one row0_40_6)) (Horizontal.join (Horizontal.one row0_40_7) (Horizontal.join (Horizontal.one row0_40_8) (Horizontal.one row0_40_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_40_10) (Horizontal.one row0_40_11)) (Horizontal.join (Horizontal.one row0_40_12) (Horizontal.join (Horizontal.one row0_40_13) (Horizontal.one row0_40_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_40_15) (Horizontal.join (Horizontal.one row0_40_16) (Horizontal.one row0_40_17))) (Horizontal.join (Horizontal.one row0_40_18) (Horizontal.join (Horizontal.one row0_40_19) (Horizontal.one row0_40_20))))))

theorem row0_41_0 : Row false 41 0 :=
  s9757

theorem row0_41_1 : Row false 41 1 :=
  s9758

theorem row0_41_2 : Row false 41 2 :=
  s9759

theorem row0_41_3 : Row false 41 3 :=
  s9760

theorem row0_41_4 : Row false 41 4 :=
  s9761

theorem row0_41_5 : Row false 41 5 :=
  s9762

theorem row0_41_6 : Row false 41 6 :=
  s9763

theorem row0_41_7 : Row false 41 7 :=
  s9764

theorem row0_41_8 : Row false 41 8 :=
  s9765

theorem row0_41_9 : Row false 41 9 :=
  s9766

theorem row0_41_10 : Row false 41 10 :=
  s9767

theorem row0_41_11 : Row false 41 11 :=
  s9768

theorem row0_41_12 : Row false 41 12 :=
  s9769

theorem row0_41_13 : Row false 41 13 :=
  s9770

theorem row0_41_14 : Row false 41 14 :=
  s9771

theorem row0_41_15 : Row false 41 15 :=
  s9772

theorem row0_41_16 : Row false 41 16 :=
  s9773

theorem row0_41_17 : Row false 41 17 :=
  s9774

theorem row0_41_18 : Row false 41 18 :=
  s9775

theorem row0_41_19 : Row false 41 19 :=
  s9776

theorem row0_41_20 : Row false 41 20 :=
  s9777

theorem vert0_41 : Vertical false 41 42 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_41_0) (Horizontal.one row0_41_1)) (Horizontal.join (Horizontal.one row0_41_2) (Horizontal.join (Horizontal.one row0_41_3) (Horizontal.one row0_41_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_41_5) (Horizontal.one row0_41_6)) (Horizontal.join (Horizontal.one row0_41_7) (Horizontal.join (Horizontal.one row0_41_8) (Horizontal.one row0_41_9))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_41_10) (Horizontal.one row0_41_11)) (Horizontal.join (Horizontal.one row0_41_12) (Horizontal.join (Horizontal.one row0_41_13) (Horizontal.one row0_41_14)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_41_15) (Horizontal.join (Horizontal.one row0_41_16) (Horizontal.one row0_41_17))) (Horizontal.join (Horizontal.one row0_41_18) (Horizontal.join (Horizontal.one row0_41_19) (Horizontal.one row0_41_20))))))

theorem row0_42_0 : Row false 42 0 :=
  s9778

theorem row0_42_1 : Row false 42 1 :=
  s9779

theorem row0_42_2 : Row false 42 2 :=
  s9780

theorem row0_42_3 : Row false 42 3 :=
  s9781

theorem row0_42_4 : Row false 42 4 :=
  s9782

theorem row0_42_5 : Row false 42 5 :=
  s9783

theorem row0_42_6 : Row false 42 6 :=
  s9784

theorem row0_42_7 : Row false 42 7 :=
  s9785

theorem row0_42_8 : Row false 42 8 :=
  s9786

theorem row0_42_9 : Row false 42 9 :=
  s9787

theorem row0_42_10 : Row false 42 10 :=
  s9788

theorem row0_42_11 : Row false 42 11 :=
  s9789

theorem row0_42_12 : Row false 42 12 :=
  s9790

theorem row0_42_13 : Row false 42 13 :=
  s9791

theorem row0_42_14 : Row false 42 14 :=
  s9792

theorem row0_42_15 : Row false 42 15 :=
  s9793

theorem row0_42_16 : Row false 42 16 :=
  s9794

theorem row0_42_17 : Row false 42 17 :=
  s9795

theorem row0_42_18 : Row false 42 18 :=
  s9796

theorem row0_42_19 : Row false 42 19 :=
  s9797

theorem row0_42_20 : Row false 42 20 :=
  s9798

theorem row0_42_21 : Row false 42 21 :=
  s9799

theorem vert0_42 : Vertical false 42 43 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_42_0) (Horizontal.one row0_42_1)) (Horizontal.join (Horizontal.one row0_42_2) (Horizontal.join (Horizontal.one row0_42_3) (Horizontal.one row0_42_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_42_5) (Horizontal.join (Horizontal.one row0_42_6) (Horizontal.one row0_42_7))) (Horizontal.join (Horizontal.one row0_42_8) (Horizontal.join (Horizontal.one row0_42_9) (Horizontal.one row0_42_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_42_11) (Horizontal.one row0_42_12)) (Horizontal.join (Horizontal.one row0_42_13) (Horizontal.join (Horizontal.one row0_42_14) (Horizontal.one row0_42_15)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_42_16) (Horizontal.join (Horizontal.one row0_42_17) (Horizontal.one row0_42_18))) (Horizontal.join (Horizontal.one row0_42_19) (Horizontal.join (Horizontal.one row0_42_20) (Horizontal.one row0_42_21))))))

theorem row0_43_0 : Row false 43 0 :=
  s9800

theorem row0_43_1 : Row false 43 1 :=
  s9801

theorem row0_43_2 : Row false 43 2 :=
  s9802

theorem row0_43_3 : Row false 43 3 :=
  s9803

theorem row0_43_4 : Row false 43 4 :=
  s9804

theorem row0_43_5 : Row false 43 5 :=
  s9805

theorem row0_43_6 : Row false 43 6 :=
  s9806

theorem row0_43_7 : Row false 43 7 :=
  s9807

theorem row0_43_8 : Row false 43 8 :=
  s9808

theorem row0_43_9 : Row false 43 9 :=
  s9809

theorem row0_43_10 : Row false 43 10 :=
  s9810

theorem row0_43_11 : Row false 43 11 :=
  s9811

theorem row0_43_12 : Row false 43 12 :=
  s9812

theorem row0_43_13 : Row false 43 13 :=
  s9813

theorem row0_43_14 : Row false 43 14 :=
  s9814

theorem row0_43_15 : Row false 43 15 :=
  s9815

theorem row0_43_16 : Row false 43 16 :=
  s9816

theorem row0_43_17 : Row false 43 17 :=
  s9817

theorem row0_43_18 : Row false 43 18 :=
  s9818

theorem row0_43_19 : Row false 43 19 :=
  s9819

theorem row0_43_20 : Row false 43 20 :=
  s9820

theorem row0_43_21 : Row false 43 21 :=
  s9821

theorem vert0_43 : Vertical false 43 44 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_43_0) (Horizontal.one row0_43_1)) (Horizontal.join (Horizontal.one row0_43_2) (Horizontal.join (Horizontal.one row0_43_3) (Horizontal.one row0_43_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_43_5) (Horizontal.join (Horizontal.one row0_43_6) (Horizontal.one row0_43_7))) (Horizontal.join (Horizontal.one row0_43_8) (Horizontal.join (Horizontal.one row0_43_9) (Horizontal.one row0_43_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_43_11) (Horizontal.one row0_43_12)) (Horizontal.join (Horizontal.one row0_43_13) (Horizontal.join (Horizontal.one row0_43_14) (Horizontal.one row0_43_15)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_43_16) (Horizontal.join (Horizontal.one row0_43_17) (Horizontal.one row0_43_18))) (Horizontal.join (Horizontal.one row0_43_19) (Horizontal.join (Horizontal.one row0_43_20) (Horizontal.one row0_43_21))))))

theorem row0_44_0 : Row false 44 0 :=
  s9822

theorem row0_44_1 : Row false 44 1 :=
  s9823

theorem row0_44_2 : Row false 44 2 :=
  s9824

theorem row0_44_3 : Row false 44 3 :=
  s9825

theorem row0_44_4 : Row false 44 4 :=
  s9826

theorem row0_44_5 : Row false 44 5 :=
  s9827

theorem row0_44_6 : Row false 44 6 :=
  s9828

theorem row0_44_7 : Row false 44 7 :=
  s9829

theorem row0_44_8 : Row false 44 8 :=
  s9830

theorem row0_44_9 : Row false 44 9 :=
  s9831

theorem row0_44_10 : Row false 44 10 :=
  s9832

theorem row0_44_11 : Row false 44 11 :=
  s9833

theorem row0_44_12 : Row false 44 12 :=
  s9834

theorem row0_44_13 : Row false 44 13 :=
  s9835

theorem row0_44_14 : Row false 44 14 :=
  s9836

theorem row0_44_15 : Row false 44 15 :=
  s9837

theorem row0_44_16 : Row false 44 16 :=
  s9838

theorem row0_44_17 : Row false 44 17 :=
  s9839

theorem row0_44_18 : Row false 44 18 :=
  s9840

theorem row0_44_19 : Row false 44 19 :=
  s9841

theorem row0_44_20 : Row false 44 20 :=
  s9842

theorem row0_44_21 : Row false 44 21 :=
  s9843

theorem row0_44_22 : Row false 44 22 :=
  s9844

theorem vert0_44 : Vertical false 44 45 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_44_0) (Horizontal.one row0_44_1)) (Horizontal.join (Horizontal.one row0_44_2) (Horizontal.join (Horizontal.one row0_44_3) (Horizontal.one row0_44_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_44_5) (Horizontal.join (Horizontal.one row0_44_6) (Horizontal.one row0_44_7))) (Horizontal.join (Horizontal.one row0_44_8) (Horizontal.join (Horizontal.one row0_44_9) (Horizontal.one row0_44_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_44_11) (Horizontal.join (Horizontal.one row0_44_12) (Horizontal.one row0_44_13))) (Horizontal.join (Horizontal.one row0_44_14) (Horizontal.join (Horizontal.one row0_44_15) (Horizontal.one row0_44_16)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_44_17) (Horizontal.join (Horizontal.one row0_44_18) (Horizontal.one row0_44_19))) (Horizontal.join (Horizontal.one row0_44_20) (Horizontal.join (Horizontal.one row0_44_21) (Horizontal.one row0_44_22))))))

theorem row0_45_0 : Row false 45 0 :=
  s9845

theorem row0_45_1 : Row false 45 1 :=
  s9846

theorem row0_45_2 : Row false 45 2 :=
  s9847

theorem row0_45_3 : Row false 45 3 :=
  s9848

theorem row0_45_4 : Row false 45 4 :=
  s9849

theorem row0_45_5 : Row false 45 5 :=
  s9850

theorem row0_45_6 : Row false 45 6 :=
  s9851

theorem row0_45_7 : Row false 45 7 :=
  s9852

theorem row0_45_8 : Row false 45 8 :=
  s9853

theorem row0_45_9 : Row false 45 9 :=
  s9854

theorem row0_45_10 : Row false 45 10 :=
  s9855

theorem row0_45_11 : Row false 45 11 :=
  s9856

theorem row0_45_12 : Row false 45 12 :=
  s9857

theorem row0_45_13 : Row false 45 13 :=
  s9858

theorem row0_45_14 : Row false 45 14 :=
  s9859

theorem row0_45_15 : Row false 45 15 :=
  s9860

theorem row0_45_16 : Row false 45 16 :=
  s9861

theorem row0_45_17 : Row false 45 17 :=
  s9862

theorem row0_45_18 : Row false 45 18 :=
  s9863

theorem row0_45_19 : Row false 45 19 :=
  s9864

theorem row0_45_20 : Row false 45 20 :=
  s9865

theorem row0_45_21 : Row false 45 21 :=
  s9866

theorem row0_45_22 : Row false 45 22 :=
  s9867

theorem vert0_45 : Vertical false 45 46 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_45_0) (Horizontal.one row0_45_1)) (Horizontal.join (Horizontal.one row0_45_2) (Horizontal.join (Horizontal.one row0_45_3) (Horizontal.one row0_45_4)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_45_5) (Horizontal.join (Horizontal.one row0_45_6) (Horizontal.one row0_45_7))) (Horizontal.join (Horizontal.one row0_45_8) (Horizontal.join (Horizontal.one row0_45_9) (Horizontal.one row0_45_10))))) (Horizontal.join (Horizontal.join (Horizontal.join (Horizontal.one row0_45_11) (Horizontal.join (Horizontal.one row0_45_12) (Horizontal.one row0_45_13))) (Horizontal.join (Horizontal.one row0_45_14) (Horizontal.join (Horizontal.one row0_45_15) (Horizontal.one row0_45_16)))) (Horizontal.join (Horizontal.join (Horizontal.one row0_45_17) (Horizontal.join (Horizontal.one row0_45_18) (Horizontal.one row0_45_19))) (Horizontal.join (Horizontal.one row0_45_20) (Horizontal.join (Horizontal.one row0_45_21) (Horizontal.one row0_45_22))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s10765 : Column true 1 0 1 2 :=
  Column.one (Ticket.close (t := ⟨true,1,0,1⟩) (by decide +kernel) s9868 s9961 s10054 s10147 s10240 s10333 s10426 s10539 s10652)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s11219 : Column true 1 0 2 3 :=
  Column.one (Ticket.close (t := ⟨true,1,0,2⟩) (by decide +kernel) s10766 s10811 s10856 s10901 s10946 s10991 s11036 s11097 s11158)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s11457 : Column true 1 0 3 4 :=
  Column.one (Ticket.close (t := ⟨true,1,0,3⟩) (by decide +kernel) s11220 s11249 s11278 s11307 s11324 s11341 s11358 s11391 s11424)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s11660 : Column true 1 0 5 6 :=
  Column.one (Ticket.close (t := ⟨true,1,0,5⟩) (by decide +kernel) s11459 s11488 s11517 s11546 s11555 s11564 s11573 s11602 s11631)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s11706 : Column true 1 0 6 7 :=
  Column.one (Ticket.close (t := ⟨true,1,0,6⟩) (by decide +kernel) s11661 s11666 s11671 s11676 s11677 s11678 s11679 s11688 s11697)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s11836 : Column true 1 0 7 8 :=
  Column.one (Ticket.close (t := ⟨true,1,0,7⟩) (by decide +kernel) s11707 s11724 s11741 s11758 s11767 s11776 s11785 s11802 s11819)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s11943 : Column true 1 0 10 11 :=
  Column.one (Ticket.close (t := ⟨true,1,0,10⟩) (by decide +kernel) s11838 s11851 s11864 s11877 s11882 s11887 s11892 s11909 s11926)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12001 : Column true 1 0 11 12 :=
  Column.one (Ticket.close (t := ⟨true,1,0,11⟩) (by decide +kernel) s11944 s11953 s11962 s11971 s11972 s11973 s11974 s11983 s11992)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12060 : Column true 1 0 13 14 :=
  Column.one (Ticket.close (t := ⟨true,1,0,13⟩) (by decide +kernel) s12003 s12012 s12021 s12030 s12031 s12032 s12033 s12042 s12051)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12118 : Column true 1 0 14 15 :=
  Column.one (Ticket.close (t := ⟨true,1,0,14⟩) (by decide +kernel) s12061 s12070 s12079 s12088 s12089 s12090 s12091 s12100 s12109)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12128 : Column true 1 0 15 16 :=
  Column.one (Ticket.close (t := ⟨true,1,0,15⟩) (by decide +kernel) s12119 s12120 s12121 s12122 s12123 s12124 s12125 s12126 s12127)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12187 : Column true 1 0 17 18 :=
  Column.one (Ticket.close (t := ⟨true,1,0,17⟩) (by decide +kernel) s12130 s12139 s12148 s12157 s12158 s12159 s12160 s12169 s12178)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12246 : Column true 1 0 19 20 :=
  Column.one (Ticket.close (t := ⟨true,1,0,19⟩) (by decide +kernel) s12189 s12198 s12207 s12216 s12217 s12218 s12219 s12228 s12237)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12257 : Column true 1 0 21 22 :=
  Column.one (Ticket.close (t := ⟨true,1,0,21⟩) (by decide +kernel) s12248 s12249 s12250 s12251 s12252 s12253 s12254 s12255 s12256)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12309 : Column true 1 0 22 23 :=
  Column.one (Ticket.close (t := ⟨true,1,0,22⟩) (by decide +kernel) s12258 s12265 s12272 s12279 s12280 s12281 s12282 s12291 s12300)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12343 : Column true 1 0 23 24 :=
  Column.one (Ticket.close (t := ⟨true,1,0,23⟩) (by decide +kernel) s12310 s12315 s12320 s12325 s12326 s12327 s12328 s12333 s12338)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12378 : Column true 1 0 26 27 :=
  Column.one (Ticket.close (t := ⟨true,1,0,26⟩) (by decide +kernel) s12345 s12350 s12355 s12360 s12361 s12362 s12363 s12368 s12373)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12413 : Column true 1 0 29 30 :=
  Column.one (Ticket.close (t := ⟨true,1,0,29⟩) (by decide +kernel) s12380 s12385 s12390 s12395 s12396 s12397 s12398 s12403 s12408)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12423 : Column true 1 0 30 31 :=
  Column.one (Ticket.close (t := ⟨true,1,0,30⟩) (by decide +kernel) s12414 s12415 s12416 s12417 s12418 s12419 s12420 s12421 s12422)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12445 : Column true 1 0 31 32 :=
  Column.one (Ticket.close (t := ⟨true,1,0,31⟩) (by decide +kernel) s12424 s12425 s12426 s12427 s12428 s12429 s12430 s12435 s12440)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12456 : Column true 1 0 33 34 :=
  Column.one (Ticket.close (t := ⟨true,1,0,33⟩) (by decide +kernel) s12447 s12448 s12449 s12450 s12451 s12452 s12453 s12454 s12455)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12490 : Column true 1 0 34 35 :=
  Column.one (Ticket.close (t := ⟨true,1,0,34⟩) (by decide +kernel) s12457 s12462 s12467 s12472 s12473 s12474 s12475 s12480 s12485)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12500 : Column true 1 0 35 36 :=
  Column.one (Ticket.close (t := ⟨true,1,0,35⟩) (by decide +kernel) s12491 s12492 s12493 s12494 s12495 s12496 s12497 s12498 s12499)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12511 : Column true 1 0 37 38 :=
  Column.one (Ticket.close (t := ⟨true,1,0,37⟩) (by decide +kernel) s12502 s12503 s12504 s12505 s12506 s12507 s12508 s12509 s12510)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12521 : Column true 1 0 38 39 :=
  Column.one (Ticket.close (t := ⟨true,1,0,38⟩) (by decide +kernel) s12512 s12513 s12514 s12515 s12516 s12517 s12518 s12519 s12520)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12531 : Column true 1 0 39 40 :=
  Column.one (Ticket.close (t := ⟨true,1,0,39⟩) (by decide +kernel) s12522 s12523 s12524 s12525 s12526 s12527 s12528 s12529 s12530)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12542 : Column true 1 0 41 42 :=
  Column.one (Ticket.close (t := ⟨true,1,0,41⟩) (by decide +kernel) s12533 s12534 s12535 s12536 s12537 s12538 s12539 s12540 s12541)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12552 : Column true 1 0 42 43 :=
  Column.one (Ticket.close (t := ⟨true,1,0,42⟩) (by decide +kernel) s12543 s12544 s12545 s12546 s12547 s12548 s12549 s12550 s12551)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12562 : Column true 1 0 43 44 :=
  Column.one (Ticket.close (t := ⟨true,1,0,43⟩) (by decide +kernel) s12553 s12554 s12555 s12556 s12557 s12558 s12559 s12560 s12561)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12573 : Column true 1 0 46 47 :=
  Column.one (Ticket.close (t := ⟨true,1,0,46⟩) (by decide +kernel) s12564 s12565 s12566 s12567 s12568 s12569 s12570 s12571 s12572)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12583 : Column true 1 0 47 48 :=
  Column.one (Ticket.close (t := ⟨true,1,0,47⟩) (by decide +kernel) s12574 s12575 s12576 s12577 s12578 s12579 s12580 s12581 s12582)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12594 : Column true 1 0 53 54 :=
  Column.one (Ticket.close (t := ⟨true,1,0,53⟩) (by decide +kernel) s12585 s12586 s12587 s12588 s12589 s12590 s12591 s12592 s12593)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12605 : Column true 1 0 55 56 :=
  Column.one (Ticket.close (t := ⟨true,1,0,55⟩) (by decide +kernel) s12596 s12597 s12598 s12599 s12600 s12601 s12602 s12603 s12604)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12616 : Column true 1 0 58 59 :=
  Column.one (Ticket.close (t := ⟨true,1,0,58⟩) (by decide +kernel) s12607 s12608 s12609 s12610 s12611 s12612 s12613 s12614 s12615)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12626 : Column true 1 0 59 60 :=
  Column.one (Ticket.close (t := ⟨true,1,0,59⟩) (by decide +kernel) s12617 s12618 s12619 s12620 s12621 s12622 s12623 s12624 s12625)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12637 : Column true 1 0 61 62 :=
  Column.one (Ticket.close (t := ⟨true,1,0,61⟩) (by decide +kernel) s12628 s12629 s12630 s12631 s12632 s12633 s12634 s12635 s12636)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12647 : Column true 1 0 62 63 :=
  Column.one (Ticket.close (t := ⟨true,1,0,62⟩) (by decide +kernel) s12638 s12639 s12640 s12641 s12642 s12643 s12644 s12645 s12646)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12658 : Column true 1 0 65 66 :=
  Column.one (Ticket.close (t := ⟨true,1,0,65⟩) (by decide +kernel) s12649 s12650 s12651 s12652 s12653 s12654 s12655 s12656 s12657)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12669 : Column true 1 0 67 68 :=
  Column.one (Ticket.close (t := ⟨true,1,0,67⟩) (by decide +kernel) s12660 s12661 s12662 s12663 s12664 s12665 s12666 s12667 s12668)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12680 : Column true 1 0 70 71 :=
  Column.one (Ticket.close (t := ⟨true,1,0,70⟩) (by decide +kernel) s12671 s12672 s12673 s12674 s12675 s12676 s12677 s12678 s12679)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12690 : Column true 1 0 71 72 :=
  Column.one (Ticket.close (t := ⟨true,1,0,71⟩) (by decide +kernel) s12681 s12682 s12683 s12684 s12685 s12686 s12687 s12688 s12689)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12701 : Column true 1 0 73 74 :=
  Column.one (Ticket.close (t := ⟨true,1,0,73⟩) (by decide +kernel) s12692 s12693 s12694 s12695 s12696 s12697 s12698 s12699 s12700)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12711 : Column true 1 0 74 75 :=
  Column.one (Ticket.close (t := ⟨true,1,0,74⟩) (by decide +kernel) s12702 s12703 s12704 s12705 s12706 s12707 s12708 s12709 s12710)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12722 : Column true 1 0 77 78 :=
  Column.one (Ticket.close (t := ⟨true,1,0,77⟩) (by decide +kernel) s12713 s12714 s12715 s12716 s12717 s12718 s12719 s12720 s12721)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12733 : Column true 1 0 79 80 :=
  Column.one (Ticket.close (t := ⟨true,1,0,79⟩) (by decide +kernel) s12724 s12725 s12726 s12727 s12728 s12729 s12730 s12731 s12732)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12744 : Column true 1 0 82 83 :=
  Column.one (Ticket.close (t := ⟨true,1,0,82⟩) (by decide +kernel) s12735 s12736 s12737 s12738 s12739 s12740 s12741 s12742 s12743)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12754 : Column true 1 0 83 84 :=
  Column.one (Ticket.close (t := ⟨true,1,0,83⟩) (by decide +kernel) s12745 s12746 s12747 s12748 s12749 s12750 s12751 s12752 s12753)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12765 : Column true 1 0 85 86 :=
  Column.one (Ticket.close (t := ⟨true,1,0,85⟩) (by decide +kernel) s12756 s12757 s12758 s12759 s12760 s12761 s12762 s12763 s12764)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12775 : Column true 1 0 86 87 :=
  Column.one (Ticket.close (t := ⟨true,1,0,86⟩) (by decide +kernel) s12766 s12767 s12768 s12769 s12770 s12771 s12772 s12773 s12774)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12786 : Column true 1 0 89 90 :=
  Column.one (Ticket.close (t := ⟨true,1,0,89⟩) (by decide +kernel) s12777 s12778 s12779 s12780 s12781 s12782 s12783 s12784 s12785)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12797 : Column true 1 0 91 92 :=
  Column.one (Ticket.close (t := ⟨true,1,0,91⟩) (by decide +kernel) s12788 s12789 s12790 s12791 s12792 s12793 s12794 s12795 s12796)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12808 : Column true 1 0 94 95 :=
  Column.one (Ticket.close (t := ⟨true,1,0,94⟩) (by decide +kernel) s12799 s12800 s12801 s12802 s12803 s12804 s12805 s12806 s12807)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12818 : Column true 1 0 95 96 :=
  Column.one (Ticket.close (t := ⟨true,1,0,95⟩) (by decide +kernel) s12809 s12810 s12811 s12812 s12813 s12814 s12815 s12816 s12817)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12829 : Column true 1 0 97 98 :=
  Column.one (Ticket.close (t := ⟨true,1,0,97⟩) (by decide +kernel) s12820 s12821 s12822 s12823 s12824 s12825 s12826 s12827 s12828)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12840 : Column true 1 0 101 102 :=
  Column.one (Ticket.close (t := ⟨true,1,0,101⟩) (by decide +kernel) s12831 s12832 s12833 s12834 s12835 s12836 s12837 s12838 s12839)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12851 : Column true 1 0 103 104 :=
  Column.one (Ticket.close (t := ⟨true,1,0,103⟩) (by decide +kernel) s12842 s12843 s12844 s12845 s12846 s12847 s12848 s12849 s12850)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12862 : Column true 1 0 106 107 :=
  Column.one (Ticket.close (t := ⟨true,1,0,106⟩) (by decide +kernel) s12853 s12854 s12855 s12856 s12857 s12858 s12859 s12860 s12861)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12872 : Column true 1 0 107 108 :=
  Column.one (Ticket.close (t := ⟨true,1,0,107⟩) (by decide +kernel) s12863 s12864 s12865 s12866 s12867 s12868 s12869 s12870 s12871)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12883 : Column true 1 0 109 110 :=
  Column.one (Ticket.close (t := ⟨true,1,0,109⟩) (by decide +kernel) s12874 s12875 s12876 s12877 s12878 s12879 s12880 s12881 s12882)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12893 : Column true 1 0 110 111 :=
  Column.one (Ticket.close (t := ⟨true,1,0,110⟩) (by decide +kernel) s12884 s12885 s12886 s12887 s12888 s12889 s12890 s12891 s12892)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12904 : Column true 1 0 113 114 :=
  Column.one (Ticket.close (t := ⟨true,1,0,113⟩) (by decide +kernel) s12895 s12896 s12897 s12898 s12899 s12900 s12901 s12902 s12903)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12915 : Column true 1 0 115 116 :=
  Column.one (Ticket.close (t := ⟨true,1,0,115⟩) (by decide +kernel) s12906 s12907 s12908 s12909 s12910 s12911 s12912 s12913 s12914)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12926 : Column true 1 0 118 119 :=
  Column.one (Ticket.close (t := ⟨true,1,0,118⟩) (by decide +kernel) s12917 s12918 s12919 s12920 s12921 s12922 s12923 s12924 s12925)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12936 : Column true 1 0 119 120 :=
  Column.one (Ticket.close (t := ⟨true,1,0,119⟩) (by decide +kernel) s12927 s12928 s12929 s12930 s12931 s12932 s12933 s12934 s12935)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12947 : Column true 1 0 122 123 :=
  Column.one (Ticket.close (t := ⟨true,1,0,122⟩) (by decide +kernel) s12938 s12939 s12940 s12941 s12942 s12943 s12944 s12945 s12946)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12958 : Column true 1 0 127 128 :=
  Column.one (Ticket.close (t := ⟨true,1,0,127⟩) (by decide +kernel) s12949 s12950 s12951 s12952 s12953 s12954 s12955 s12956 s12957)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12969 : Column true 1 0 130 131 :=
  Column.one (Ticket.close (t := ⟨true,1,0,130⟩) (by decide +kernel) s12960 s12961 s12962 s12963 s12964 s12965 s12966 s12967 s12968)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12979 : Column true 1 0 131 132 :=
  Column.one (Ticket.close (t := ⟨true,1,0,131⟩) (by decide +kernel) s12970 s12971 s12972 s12973 s12974 s12975 s12976 s12977 s12978)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s12990 : Column true 1 0 133 134 :=
  Column.one (Ticket.close (t := ⟨true,1,0,133⟩) (by decide +kernel) s12981 s12982 s12983 s12984 s12985 s12986 s12987 s12988 s12989)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13000 : Column true 1 0 134 135 :=
  Column.one (Ticket.close (t := ⟨true,1,0,134⟩) (by decide +kernel) s12991 s12992 s12993 s12994 s12995 s12996 s12997 s12998 s12999)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13014 : Column true 1 0 142 143 :=
  Column.one (Ticket.close (t := ⟨true,1,0,142⟩) (by decide +kernel) s13005 s13006 s13007 s13008 s13009 s13010 s13011 s13012 s13013)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13026 : Column true 1 0 146 147 :=
  Column.one (Ticket.close (t := ⟨true,1,0,146⟩) (by decide +kernel) s13017 s13018 s13019 s13020 s13021 s13022 s13023 s13024 s13025)

theorem row1_1_0 : Row true 1 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s10765 s11219) (Column.join s11457 (Column.join s11458 s11660))) (Column.join (Column.join s11706 (Column.join s11836 s11837)) (Column.join s11943 (Column.join s12001 s12002)))) (Column.join (Column.join (Column.join s12060 (Column.join s12118 s12128)) (Column.join s12129 (Column.join s12187 s12188))) (Column.join (Column.join s12246 (Column.join s12247 s12257)) (Column.join s12309 (Column.join s12343 s12344))))) (Column.join (Column.join (Column.join (Column.join s12378 s12379) (Column.join s12413 (Column.join s12423 s12445))) (Column.join (Column.join s12446 (Column.join s12456 s12490)) (Column.join s12500 (Column.join s12501 s12511)))) (Column.join (Column.join (Column.join s12521 (Column.join s12531 s12532)) (Column.join s12542 (Column.join s12552 s12562))) (Column.join (Column.join s12563 (Column.join s12573 s12583)) (Column.join s12584 (Column.join s12594 s12595)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s12605 s12606) (Column.join s12616 (Column.join s12626 s12627))) (Column.join (Column.join s12637 (Column.join s12647 s12648)) (Column.join s12658 (Column.join s12659 s12669)))) (Column.join (Column.join (Column.join s12670 (Column.join s12680 s12690)) (Column.join s12691 (Column.join s12701 s12711))) (Column.join (Column.join s12712 (Column.join s12722 s12723)) (Column.join s12733 (Column.join s12734 s12744))))) (Column.join (Column.join (Column.join (Column.join s12754 s12755) (Column.join s12765 (Column.join s12775 s12776))) (Column.join (Column.join s12786 (Column.join s12787 s12797)) (Column.join s12798 (Column.join s12808 s12818)))) (Column.join (Column.join (Column.join s12819 (Column.join s12829 s12830)) (Column.join s12840 (Column.join s12841 s12851))) (Column.join (Column.join s12852 (Column.join s12862 s12872)) (Column.join s12873 (Column.join s12883 s12893))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s12894 s12904) (Column.join s12905 (Column.join s12915 s12916))) (Column.join (Column.join s12926 (Column.join s12936 s12937)) (Column.join s12947 (Column.join s12948 s12958)))) (Column.join (Column.join (Column.join s12959 (Column.join s12969 s12979)) (Column.join s12980 (Column.join s12990 s13000))) (Column.join (Column.join s13001 (Column.join s13002 s13003)) (Column.join s13004 (Column.join s13014 s13015))))) (Column.join (Column.join (Column.join (Column.join s13016 s13026) (Column.join s13027 (Column.join s13028 s13029))) (Column.join (Column.join s13030 (Column.join s13031 s13032)) (Column.join s13033 (Column.join s13034 s13035)))) (Column.join (Column.join (Column.join s13036 (Column.join s13037 s13038)) (Column.join s13039 (Column.join s13040 s13041))) (Column.join (Column.join s13042 (Column.join s13043 s13044)) (Column.join s13045 (Column.join s13046 s13047)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s13048 s13049) (Column.join s13050 (Column.join s13051 s13052))) (Column.join (Column.join s13053 (Column.join s13054 s13055)) (Column.join s13056 (Column.join s13057 s13058)))) (Column.join (Column.join (Column.join s13059 (Column.join s13060 s13061)) (Column.join s13062 (Column.join s13063 s13064))) (Column.join (Column.join s13065 (Column.join s13066 s13067)) (Column.join s13068 (Column.join s13069 s13070))))) (Column.join (Column.join (Column.join (Column.join s13071 s13072) (Column.join s13073 (Column.join s13074 s13075))) (Column.join (Column.join s13076 (Column.join s13077 s13078)) (Column.join s13079 (Column.join s13080 s13081)))) (Column.join (Column.join (Column.join s13082 (Column.join s13083 s13084)) (Column.join s13085 (Column.join s13086 s13087))) (Column.join (Column.join s13088 (Column.join s13089 s13090)) (Column.join s13091 (Column.join s13092 s13093)))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s13094 s13095) (Column.join s13096 (Column.join s13097 s13098))) (Column.join (Column.join s13099 (Column.join s13100 s13101)) (Column.join s13102 (Column.join s13103 s13104)))) (Column.join (Column.join (Column.join s13105 (Column.join s13106 s13107)) (Column.join s13108 (Column.join s13109 s13110))) (Column.join (Column.join s13111 (Column.join s13112 s13113)) (Column.join s13114 (Column.join s13115 s13116))))) (Column.join (Column.join (Column.join (Column.join s13117 s13118) (Column.join s13119 (Column.join s13120 s13121))) (Column.join (Column.join s13122 (Column.join s13123 s13124)) (Column.join s13125 (Column.join s13126 s13127)))) (Column.join (Column.join (Column.join s13128 (Column.join s13129 s13130)) (Column.join s13131 (Column.join s13132 s13133))) (Column.join (Column.join s13134 (Column.join s13135 s13136)) (Column.join s13137 (Column.join s13138 s13139)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s13140 s13141) (Column.join s13142 (Column.join s13143 s13144))) (Column.join (Column.join s13145 (Column.join s13146 s13147)) (Column.join s13148 (Column.join s13149 s13150)))) (Column.join (Column.join (Column.join s13151 (Column.join s13152 s13153)) (Column.join s13154 (Column.join s13155 s13156))) (Column.join (Column.join s13157 (Column.join s13158 s13159)) (Column.join s13160 (Column.join s13161 s13162))))) (Column.join (Column.join (Column.join (Column.join s13163 s13164) (Column.join s13165 (Column.join s13166 s13167))) (Column.join (Column.join s13168 (Column.join s13169 s13170)) (Column.join s13171 (Column.join s13172 s13173)))) (Column.join (Column.join (Column.join s13174 (Column.join s13175 s13176)) (Column.join s13177 (Column.join s13178 s13179))) (Column.join (Column.join s13180 (Column.join s13181 s13182)) (Column.join s13183 (Column.join s13184 s13185))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s13186 s13187) (Column.join s13188 (Column.join s13189 s13190))) (Column.join (Column.join s13191 (Column.join s13192 s13193)) (Column.join s13194 (Column.join s13195 s13196)))) (Column.join (Column.join (Column.join s13197 (Column.join s13198 s13199)) (Column.join s13200 (Column.join s13201 s13202))) (Column.join (Column.join s13203 (Column.join s13204 s13205)) (Column.join s13206 (Column.join s13207 s13208))))) (Column.join (Column.join (Column.join (Column.join s13209 s13210) (Column.join s13211 (Column.join s13212 s13213))) (Column.join (Column.join s13214 (Column.join s13215 s13216)) (Column.join s13217 (Column.join s13218 s13219)))) (Column.join (Column.join (Column.join s13220 (Column.join s13221 s13222)) (Column.join s13223 (Column.join s13224 s13225))) (Column.join (Column.join s13226 (Column.join s13227 s13228)) (Column.join s13229 (Column.join s13230 s13231)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s13232 s13233) (Column.join s13234 (Column.join s13235 s13236))) (Column.join (Column.join s13237 (Column.join s13238 s13239)) (Column.join s13240 (Column.join s13241 s13242)))) (Column.join (Column.join (Column.join s13243 (Column.join s13244 s13245)) (Column.join s13246 (Column.join s13247 s13248))) (Column.join (Column.join s13249 (Column.join s13250 s13251)) (Column.join s13252 (Column.join s13253 s13254))))) (Column.join (Column.join (Column.join (Column.join s13255 (Column.join s13256 s13257)) (Column.join s13258 (Column.join s13259 s13260))) (Column.join (Column.join s13261 (Column.join s13262 s13263)) (Column.join s13264 (Column.join s13265 s13266)))) (Column.join (Column.join (Column.join s13267 (Column.join s13268 s13269)) (Column.join s13270 (Column.join s13271 s13272))) (Column.join (Column.join s13273 (Column.join s13274 s13275)) (Column.join s13276 (Column.join s13277 s13278)))))))))

theorem vert1_1 : Vertical true 1 2 :=
  Vertical.one (Horizontal.one row1_1_0)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13337 : Column true 2 0 3 4 :=
  Column.one (Ticket.close (t := ⟨true,2,0,3⟩) (by decide +kernel) s13280 s13285 s13290 s13295 s13300 s13305 s13310 s13319 s13328)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13456 : Column true 2 0 5 6 :=
  Column.one (Ticket.close (t := ⟨true,2,0,5⟩) (by decide +kernel) s13339 s13352 s13365 s13378 s13387 s13396 s13405 s13422 s13439)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13527 : Column true 2 0 7 8 :=
  Column.one (Ticket.close (t := ⟨true,2,0,7⟩) (by decide +kernel) s13458 s13467 s13476 s13485 s13490 s13495 s13500 s13509 s13518)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13574 : Column true 2 0 11 12 :=
  Column.one (Ticket.close (t := ⟨true,2,0,11⟩) (by decide +kernel) s13529 s13534 s13539 s13544 s13545 s13546 s13547 s13556 s13565)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13609 : Column true 2 0 13 14 :=
  Column.one (Ticket.close (t := ⟨true,2,0,13⟩) (by decide +kernel) s13576 s13581 s13586 s13591 s13592 s13593 s13594 s13599 s13604)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13620 : Column true 2 0 15 16 :=
  Column.one (Ticket.close (t := ⟨true,2,0,15⟩) (by decide +kernel) s13611 s13612 s13613 s13614 s13615 s13616 s13617 s13618 s13619)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13655 : Column true 2 0 17 18 :=
  Column.one (Ticket.close (t := ⟨true,2,0,17⟩) (by decide +kernel) s13622 s13627 s13632 s13637 s13638 s13639 s13640 s13645 s13650)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13666 : Column true 2 0 19 20 :=
  Column.one (Ticket.close (t := ⟨true,2,0,19⟩) (by decide +kernel) s13657 s13658 s13659 s13660 s13661 s13662 s13663 s13664 s13665)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13677 : Column true 2 0 21 22 :=
  Column.one (Ticket.close (t := ⟨true,2,0,21⟩) (by decide +kernel) s13668 s13669 s13670 s13671 s13672 s13673 s13674 s13675 s13676)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13688 : Column true 2 0 23 24 :=
  Column.one (Ticket.close (t := ⟨true,2,0,23⟩) (by decide +kernel) s13679 s13680 s13681 s13682 s13683 s13684 s13685 s13686 s13687)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13699 : Column true 2 0 29 30 :=
  Column.one (Ticket.close (t := ⟨true,2,0,29⟩) (by decide +kernel) s13690 s13691 s13692 s13693 s13694 s13695 s13696 s13697 s13698)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13710 : Column true 2 0 31 32 :=
  Column.one (Ticket.close (t := ⟨true,2,0,31⟩) (by decide +kernel) s13701 s13702 s13703 s13704 s13705 s13706 s13707 s13708 s13709)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13721 : Column true 2 0 35 36 :=
  Column.one (Ticket.close (t := ⟨true,2,0,35⟩) (by decide +kernel) s13712 s13713 s13714 s13715 s13716 s13717 s13718 s13719 s13720)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13732 : Column true 2 0 37 38 :=
  Column.one (Ticket.close (t := ⟨true,2,0,37⟩) (by decide +kernel) s13723 s13724 s13725 s13726 s13727 s13728 s13729 s13730 s13731)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13743 : Column true 2 0 41 42 :=
  Column.one (Ticket.close (t := ⟨true,2,0,41⟩) (by decide +kernel) s13734 s13735 s13736 s13737 s13738 s13739 s13740 s13741 s13742)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13754 : Column true 2 0 43 44 :=
  Column.one (Ticket.close (t := ⟨true,2,0,43⟩) (by decide +kernel) s13745 s13746 s13747 s13748 s13749 s13750 s13751 s13752 s13753)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13765 : Column true 2 0 47 48 :=
  Column.one (Ticket.close (t := ⟨true,2,0,47⟩) (by decide +kernel) s13756 s13757 s13758 s13759 s13760 s13761 s13762 s13763 s13764)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13776 : Column true 2 0 53 54 :=
  Column.one (Ticket.close (t := ⟨true,2,0,53⟩) (by decide +kernel) s13767 s13768 s13769 s13770 s13771 s13772 s13773 s13774 s13775)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13787 : Column true 2 0 55 56 :=
  Column.one (Ticket.close (t := ⟨true,2,0,55⟩) (by decide +kernel) s13778 s13779 s13780 s13781 s13782 s13783 s13784 s13785 s13786)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13798 : Column true 2 0 59 60 :=
  Column.one (Ticket.close (t := ⟨true,2,0,59⟩) (by decide +kernel) s13789 s13790 s13791 s13792 s13793 s13794 s13795 s13796 s13797)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13809 : Column true 2 0 61 62 :=
  Column.one (Ticket.close (t := ⟨true,2,0,61⟩) (by decide +kernel) s13800 s13801 s13802 s13803 s13804 s13805 s13806 s13807 s13808)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13820 : Column true 2 0 65 66 :=
  Column.one (Ticket.close (t := ⟨true,2,0,65⟩) (by decide +kernel) s13811 s13812 s13813 s13814 s13815 s13816 s13817 s13818 s13819)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13831 : Column true 2 0 67 68 :=
  Column.one (Ticket.close (t := ⟨true,2,0,67⟩) (by decide +kernel) s13822 s13823 s13824 s13825 s13826 s13827 s13828 s13829 s13830)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13842 : Column true 2 0 71 72 :=
  Column.one (Ticket.close (t := ⟨true,2,0,71⟩) (by decide +kernel) s13833 s13834 s13835 s13836 s13837 s13838 s13839 s13840 s13841)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13853 : Column true 2 0 73 74 :=
  Column.one (Ticket.close (t := ⟨true,2,0,73⟩) (by decide +kernel) s13844 s13845 s13846 s13847 s13848 s13849 s13850 s13851 s13852)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s13864 : Column true 2 0 77 78 :=
  Column.one (Ticket.close (t := ⟨true,2,0,77⟩) (by decide +kernel) s13855 s13856 s13857 s13858 s13859 s13860 s13861 s13862 s13863)

theorem row1_2_0 : Row true 2 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s13279 s13337) (Column.join s13338 s13456)) (Column.join (Column.join s13457 s13527) (Column.join s13528 (Column.join s13574 s13575)))) (Column.join (Column.join (Column.join s13609 s13610) (Column.join s13620 s13621)) (Column.join (Column.join s13655 s13656) (Column.join s13666 (Column.join s13667 s13677))))) (Column.join (Column.join (Column.join (Column.join s13678 s13688) (Column.join s13689 s13699)) (Column.join (Column.join s13700 s13710) (Column.join s13711 (Column.join s13721 s13722)))) (Column.join (Column.join (Column.join s13732 s13733) (Column.join s13743 (Column.join s13744 s13754))) (Column.join (Column.join s13755 s13765) (Column.join s13766 (Column.join s13776 s13777)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s13787 s13788) (Column.join s13798 s13799)) (Column.join (Column.join s13809 s13810) (Column.join s13820 (Column.join s13821 s13831)))) (Column.join (Column.join (Column.join s13832 s13842) (Column.join s13843 s13853)) (Column.join (Column.join s13854 s13864) (Column.join s13865 (Column.join s13866 s13867))))) (Column.join (Column.join (Column.join (Column.join s13868 s13869) (Column.join s13870 s13871)) (Column.join (Column.join s13872 s13873) (Column.join s13874 (Column.join s13875 s13876)))) (Column.join (Column.join (Column.join s13877 s13878) (Column.join s13879 (Column.join s13880 s13881))) (Column.join (Column.join s13882 s13883) (Column.join s13884 (Column.join s13885 s13886))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s13887 s13888) (Column.join s13889 s13890)) (Column.join (Column.join s13891 s13892) (Column.join s13893 (Column.join s13894 s13895)))) (Column.join (Column.join (Column.join s13896 s13897) (Column.join s13898 s13899)) (Column.join (Column.join s13900 s13901) (Column.join s13902 (Column.join s13903 s13904))))) (Column.join (Column.join (Column.join (Column.join s13905 s13906) (Column.join s13907 s13908)) (Column.join (Column.join s13909 s13910) (Column.join s13911 (Column.join s13912 s13913)))) (Column.join (Column.join (Column.join s13914 s13915) (Column.join s13916 (Column.join s13917 s13918))) (Column.join (Column.join s13919 s13920) (Column.join s13921 (Column.join s13922 s13923)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s13924 s13925) (Column.join s13926 s13927)) (Column.join (Column.join s13928 s13929) (Column.join s13930 (Column.join s13931 s13932)))) (Column.join (Column.join (Column.join s13933 s13934) (Column.join s13935 (Column.join s13936 s13937))) (Column.join (Column.join s13938 s13939) (Column.join s13940 (Column.join s13941 s13942))))) (Column.join (Column.join (Column.join (Column.join s13943 s13944) (Column.join s13945 s13946)) (Column.join (Column.join s13947 s13948) (Column.join s13949 (Column.join s13950 s13951)))) (Column.join (Column.join (Column.join s13952 s13953) (Column.join s13954 (Column.join s13955 s13956))) (Column.join (Column.join s13957 s13958) (Column.join s13959 (Column.join s13960 s13961))))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14188 : Column true 2 1 3 4 :=
  Column.one (Ticket.close (t := ⟨true,2,1,3⟩) (by decide +kernel) s13963 s13992 s14021 s14050 s14067 s14084 s14101 s14130 s14159)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14259 : Column true 2 1 7 8 :=
  Column.one (Ticket.close (t := ⟨true,2,1,7⟩) (by decide +kernel) s14190 s14199 s14208 s14217 s14222 s14227 s14232 s14241 s14250)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14318 : Column true 2 1 9 10 :=
  Column.one (Ticket.close (t := ⟨true,2,1,9⟩) (by decide +kernel) s14261 s14270 s14279 s14288 s14289 s14290 s14291 s14300 s14309)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14329 : Column true 2 1 11 12 :=
  Column.one (Ticket.close (t := ⟨true,2,1,11⟩) (by decide +kernel) s14320 s14321 s14322 s14323 s14324 s14325 s14326 s14327 s14328)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14364 : Column true 2 1 15 16 :=
  Column.one (Ticket.close (t := ⟨true,2,1,15⟩) (by decide +kernel) s14331 s14336 s14341 s14346 s14347 s14348 s14349 s14354 s14359)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14375 : Column true 2 1 17 18 :=
  Column.one (Ticket.close (t := ⟨true,2,1,17⟩) (by decide +kernel) s14366 s14367 s14368 s14369 s14370 s14371 s14372 s14373 s14374)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14386 : Column true 2 1 19 20 :=
  Column.one (Ticket.close (t := ⟨true,2,1,19⟩) (by decide +kernel) s14377 s14378 s14379 s14380 s14381 s14382 s14383 s14384 s14385)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14397 : Column true 2 1 21 22 :=
  Column.one (Ticket.close (t := ⟨true,2,1,21⟩) (by decide +kernel) s14388 s14389 s14390 s14391 s14392 s14393 s14394 s14395 s14396)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14408 : Column true 2 1 27 28 :=
  Column.one (Ticket.close (t := ⟨true,2,1,27⟩) (by decide +kernel) s14399 s14400 s14401 s14402 s14403 s14404 s14405 s14406 s14407)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14419 : Column true 2 1 31 32 :=
  Column.one (Ticket.close (t := ⟨true,2,1,31⟩) (by decide +kernel) s14410 s14411 s14412 s14413 s14414 s14415 s14416 s14417 s14418)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14430 : Column true 2 1 33 34 :=
  Column.one (Ticket.close (t := ⟨true,2,1,33⟩) (by decide +kernel) s14421 s14422 s14423 s14424 s14425 s14426 s14427 s14428 s14429)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14441 : Column true 2 1 37 38 :=
  Column.one (Ticket.close (t := ⟨true,2,1,37⟩) (by decide +kernel) s14432 s14433 s14434 s14435 s14436 s14437 s14438 s14439 s14440)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14452 : Column true 2 1 39 40 :=
  Column.one (Ticket.close (t := ⟨true,2,1,39⟩) (by decide +kernel) s14443 s14444 s14445 s14446 s14447 s14448 s14449 s14450 s14451)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14463 : Column true 2 1 43 44 :=
  Column.one (Ticket.close (t := ⟨true,2,1,43⟩) (by decide +kernel) s14454 s14455 s14456 s14457 s14458 s14459 s14460 s14461 s14462)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14474 : Column true 2 1 45 46 :=
  Column.one (Ticket.close (t := ⟨true,2,1,45⟩) (by decide +kernel) s14465 s14466 s14467 s14468 s14469 s14470 s14471 s14472 s14473)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14485 : Column true 2 1 49 50 :=
  Column.one (Ticket.close (t := ⟨true,2,1,49⟩) (by decide +kernel) s14476 s14477 s14478 s14479 s14480 s14481 s14482 s14483 s14484)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14496 : Column true 2 1 51 52 :=
  Column.one (Ticket.close (t := ⟨true,2,1,51⟩) (by decide +kernel) s14487 s14488 s14489 s14490 s14491 s14492 s14493 s14494 s14495)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14507 : Column true 2 1 55 56 :=
  Column.one (Ticket.close (t := ⟨true,2,1,55⟩) (by decide +kernel) s14498 s14499 s14500 s14501 s14502 s14503 s14504 s14505 s14506)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14518 : Column true 2 1 57 58 :=
  Column.one (Ticket.close (t := ⟨true,2,1,57⟩) (by decide +kernel) s14509 s14510 s14511 s14512 s14513 s14514 s14515 s14516 s14517)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14529 : Column true 2 1 67 68 :=
  Column.one (Ticket.close (t := ⟨true,2,1,67⟩) (by decide +kernel) s14520 s14521 s14522 s14523 s14524 s14525 s14526 s14527 s14528)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s14540 : Column true 2 1 69 70 :=
  Column.one (Ticket.close (t := ⟨true,2,1,69⟩) (by decide +kernel) s14531 s14532 s14533 s14534 s14535 s14536 s14537 s14538 s14539)

theorem row1_2_1 : Row true 2 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s13962 s14188) (Column.join s14189 s14259)) (Column.join (Column.join s14260 s14318) (Column.join s14319 s14329))) (Column.join (Column.join (Column.join s14330 s14364) (Column.join s14365 s14375)) (Column.join (Column.join s14376 s14386) (Column.join s14387 s14397)))) (Column.join (Column.join (Column.join (Column.join s14398 s14408) (Column.join s14409 s14419)) (Column.join (Column.join s14420 s14430) (Column.join s14431 s14441))) (Column.join (Column.join (Column.join s14442 s14452) (Column.join s14453 s14463)) (Column.join (Column.join s14464 s14474) (Column.join s14475 s14485))))) (Column.join (Column.join (Column.join (Column.join (Column.join s14486 s14496) (Column.join s14497 s14507)) (Column.join (Column.join s14508 s14518) (Column.join s14519 s14529))) (Column.join (Column.join (Column.join s14530 s14540) (Column.join s14541 s14542)) (Column.join (Column.join s14543 s14544) (Column.join s14545 s14546)))) (Column.join (Column.join (Column.join (Column.join s14547 s14548) (Column.join s14549 s14550)) (Column.join (Column.join s14551 s14552) (Column.join s14553 s14554))) (Column.join (Column.join (Column.join s14555 s14556) (Column.join s14557 s14558)) (Column.join (Column.join s14559 s14560) (Column.join s14561 s14562)))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s14563 s14564) (Column.join s14565 s14566)) (Column.join (Column.join s14567 s14568) (Column.join s14569 s14570))) (Column.join (Column.join (Column.join s14571 s14572) (Column.join s14573 s14574)) (Column.join (Column.join s14575 s14576) (Column.join s14577 s14578)))) (Column.join (Column.join (Column.join (Column.join s14579 s14580) (Column.join s14581 s14582)) (Column.join (Column.join s14583 s14584) (Column.join s14585 s14586))) (Column.join (Column.join (Column.join s14587 s14588) (Column.join s14589 s14590)) (Column.join (Column.join s14591 s14592) (Column.join s14593 s14594))))) (Column.join (Column.join (Column.join (Column.join (Column.join s14595 s14596) (Column.join s14597 s14598)) (Column.join (Column.join s14599 s14600) (Column.join s14601 s14602))) (Column.join (Column.join (Column.join s14603 s14604) (Column.join s14605 s14606)) (Column.join (Column.join s14607 s14608) (Column.join s14609 s14610)))) (Column.join (Column.join (Column.join (Column.join s14611 s14612) (Column.join s14613 s14614)) (Column.join (Column.join s14615 s14616) (Column.join s14617 s14618))) (Column.join (Column.join (Column.join s14619 s14620) (Column.join s14621 s14622)) (Column.join (Column.join s14623 s14624) (Column.join s14625 (Column.join s14626 s14627))))))))

theorem vert1_2 : Vertical true 2 3 :=
  Vertical.one (Horizontal.join (Horizontal.one row1_2_0) (Horizontal.one row1_2_1))

end BealWork.Packed
