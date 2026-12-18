import Conjectures.ArxivProblems.FactorialSeparation.Part02

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_427 : thetaBlock 0 0 427 = 72849 :=
  thetaBlock_increment prefix0_424 ((thetaFold_eq 0 424 3).symm.trans thetaStep0_424) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_426 : (∑ i ∈ Nat.primesLE 426, approxBitsLo i) = 72849 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 426).trans prefix0_427
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_427 : thetaFold 0 427 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_428 : thetaBlock 0 0 428 = 72849 :=
  thetaBlock_increment prefix0_427 ((thetaFold_eq 0 427 1).symm.trans thetaStep0_427) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_427 : (∑ i ∈ Nat.primesLE 427, approxBitsLo i) = 72849 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 427).trans prefix0_428
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_428 : thetaFold 0 428 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_429 : thetaBlock 0 0 429 = 72849 :=
  thetaBlock_increment prefix0_428 ((thetaFold_eq 0 428 1).symm.trans thetaStep0_428) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_428 : (∑ i ∈ Nat.primesLE 428, approxBitsLo i) = 72849 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 428).trans prefix0_429
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_429 : thetaFold 0 429 3 = 1119 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_432 : thetaBlock 0 0 432 = 73968 :=
  thetaBlock_increment prefix0_429 ((thetaFold_eq 0 429 3).symm.trans thetaStep0_429) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_431 : (∑ i ∈ Nat.primesLE 431, approxBitsLo i) = 73968 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 431).trans prefix0_432
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_432 : thetaFold 0 432 12 = 3367 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_444 : thetaBlock 0 0 444 = 77335 :=
  thetaBlock_increment prefix0_432 ((thetaFold_eq 0 432 12).symm.trans thetaStep0_432) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_443 : (∑ i ∈ Nat.primesLE 443, approxBitsLo i) = 77335 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 443).trans prefix0_444
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_444 : thetaFold 0 444 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_445 : thetaBlock 0 0 445 = 77335 :=
  thetaBlock_increment prefix0_444 ((thetaFold_eq 0 444 1).symm.trans thetaStep0_444) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_444 : (∑ i ∈ Nat.primesLE 444, approxBitsLo i) = 77335 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 444).trans prefix0_445
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_445 : thetaFold 0 445 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_446 : thetaBlock 0 0 446 = 77335 :=
  thetaBlock_increment prefix0_445 ((thetaFold_eq 0 445 1).symm.trans thetaStep0_445) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_445 : (∑ i ∈ Nat.primesLE 445, approxBitsLo i) = 77335 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 445).trans prefix0_446
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_446 : thetaFold 0 446 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_448 : thetaBlock 0 0 448 = 77335 :=
  thetaBlock_increment prefix0_446 ((thetaFold_eq 0 446 2).symm.trans thetaStep0_446) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_447 : (∑ i ∈ Nat.primesLE 447, approxBitsLo i) = 77335 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 447).trans prefix0_448
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_448 : thetaFold 0 448 4 = 1127 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_452 : thetaBlock 0 0 452 = 78462 :=
  thetaBlock_increment prefix0_448 ((thetaFold_eq 0 448 4).symm.trans thetaStep0_448) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_451 : (∑ i ∈ Nat.primesLE 451, approxBitsLo i) = 78462 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 451).trans prefix0_452
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_452 : thetaFold 0 452 7 = 1130 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_459 : thetaBlock 0 0 459 = 79592 :=
  thetaBlock_increment prefix0_452 ((thetaFold_eq 0 452 7).symm.trans thetaStep0_452) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_458 : (∑ i ∈ Nat.primesLE 458, approxBitsLo i) = 79592 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 458).trans prefix0_459
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_459 : thetaFold 0 459 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_461 : thetaBlock 0 0 461 = 79592 :=
  thetaBlock_increment prefix0_459 ((thetaFold_eq 0 459 2).symm.trans thetaStep0_459) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_460 : (∑ i ∈ Nat.primesLE 460, approxBitsLo i) = 79592 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 460).trans prefix0_461
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_461 : thetaFold 0 461 4 = 2265 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_465 : thetaBlock 0 0 465 = 81857 :=
  thetaBlock_increment prefix0_461 ((thetaFold_eq 0 461 4).symm.trans thetaStep0_461) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_464 : (∑ i ∈ Nat.primesLE 464, approxBitsLo i) = 81857 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 464).trans prefix0_465
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_465 : thetaFold 0 465 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_467 : thetaBlock 0 0 467 = 81857 :=
  thetaBlock_increment prefix0_465 ((thetaFold_eq 0 465 2).symm.trans thetaStep0_465) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_466 : (∑ i ∈ Nat.primesLE 466, approxBitsLo i) = 81857 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 466).trans prefix0_467
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_467 : thetaFold 0 467 6 = 1134 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_473 : thetaBlock 0 0 473 = 82991 :=
  thetaBlock_increment prefix0_467 ((thetaFold_eq 0 467 6).symm.trans thetaStep0_467) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_472 : (∑ i ∈ Nat.primesLE 472, approxBitsLo i) = 82991 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 472).trans prefix0_473
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_473 : thetaFold 0 473 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_475 : thetaBlock 0 0 475 = 82991 :=
  thetaBlock_increment prefix0_473 ((thetaFold_eq 0 473 2).symm.trans thetaStep0_473) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_474 : (∑ i ∈ Nat.primesLE 474, approxBitsLo i) = 82991 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 474).trans prefix0_475
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_475 : thetaFold 0 475 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_476 : thetaBlock 0 0 476 = 82991 :=
  thetaBlock_increment prefix0_475 ((thetaFold_eq 0 475 1).symm.trans thetaStep0_475) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_475 : (∑ i ∈ Nat.primesLE 475, approxBitsLo i) = 82991 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 475).trans prefix0_476
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_476 : thetaFold 0 476 9 = 1139 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_485 : thetaBlock 0 0 485 = 84130 :=
  thetaBlock_increment prefix0_476 ((thetaFold_eq 0 476 9).symm.trans thetaStep0_476) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_484 : (∑ i ∈ Nat.primesLE 484, approxBitsLo i) = 84130 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 484).trans prefix0_485
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_485 : thetaFold 0 485 3 = 1142 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_488 : thetaBlock 0 0 488 = 85272 :=
  thetaBlock_increment prefix0_485 ((thetaFold_eq 0 485 3).symm.trans thetaStep0_485) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_487 : (∑ i ∈ Nat.primesLE 487, approxBitsLo i) = 85272 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 487).trans prefix0_488
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_488 : thetaFold 0 488 12 = 2289 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_500 : thetaBlock 0 0 500 = 87561 :=
  thetaBlock_increment prefix0_488 ((thetaFold_eq 0 488 12).symm.trans thetaStep0_488) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_499 : (∑ i ∈ Nat.primesLE 499, approxBitsLo i) = 87561 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 499).trans prefix0_500
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_500 : thetaFold 0 500 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_501 : thetaBlock 0 0 501 = 87561 :=
  thetaBlock_increment prefix0_500 ((thetaFold_eq 0 500 1).symm.trans thetaStep0_500) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_500 : (∑ i ∈ Nat.primesLE 500, approxBitsLo i) = 87561 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 500).trans prefix0_501
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_501 : thetaFold 0 501 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_502 : thetaBlock 0 0 502 = 87561 :=
  thetaBlock_increment prefix0_501 ((thetaFold_eq 0 501 1).symm.trans thetaStep0_501) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_501 : (∑ i ∈ Nat.primesLE 501, approxBitsLo i) = 87561 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 501).trans prefix0_502
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_502 : thetaFold 0 502 7 = 1148 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_509 : thetaBlock 0 0 509 = 88709 :=
  thetaBlock_increment prefix0_502 ((thetaFold_eq 0 502 7).symm.trans thetaStep0_502) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_508 : (∑ i ∈ Nat.primesLE 508, approxBitsLo i) = 88709 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 508).trans prefix0_509
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_509 : thetaFold 0 509 3 = 1150 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_512 : thetaBlock 0 0 512 = 89859 :=
  thetaBlock_increment prefix0_509 ((thetaFold_eq 0 509 3).symm.trans thetaStep0_509) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_511 : (∑ i ∈ Nat.primesLE 511, approxBitsLo i) = 89859 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 511).trans prefix0_512
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_512 : thetaFold 0 512 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_519 : thetaBlock 0 0 519 = 89859 :=
  thetaBlock_increment prefix0_512 ((thetaFold_eq 0 512 7).symm.trans thetaStep0_512) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_518 : (∑ i ∈ Nat.primesLE 518, approxBitsLo i) = 89859 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 518).trans prefix0_519
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_519 : thetaFold 0 519 13 = 2308 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_532 : thetaBlock 0 0 532 = 92167 :=
  thetaBlock_increment prefix0_519 ((thetaFold_eq 0 519 13).symm.trans thetaStep0_519) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_531 : (∑ i ∈ Nat.primesLE 531, approxBitsLo i) = 92167 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 531).trans prefix0_532
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_532 : thetaFold 0 532 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_535 : thetaBlock 0 0 535 = 92167 :=
  thetaBlock_increment prefix0_532 ((thetaFold_eq 0 532 3).symm.trans thetaStep0_532) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_534 : (∑ i ∈ Nat.primesLE 534, approxBitsLo i) = 92167 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 534).trans prefix0_535
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_535 : thetaFold 0 535 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_540 : thetaBlock 0 0 540 = 92167 :=
  thetaBlock_increment prefix0_535 ((thetaFold_eq 0 535 5).symm.trans thetaStep0_535) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_539 : (∑ i ∈ Nat.primesLE 539, approxBitsLo i) = 92167 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 539).trans prefix0_540
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_540 : thetaFold 0 540 3 = 1161 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_543 : thetaBlock 0 0 543 = 93328 :=
  thetaBlock_increment prefix0_540 ((thetaFold_eq 0 540 3).symm.trans thetaStep0_540) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_542 : (∑ i ∈ Nat.primesLE 542, approxBitsLo i) = 93328 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 542).trans prefix0_543
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_543 : thetaFold 0 543 6 = 1163 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_549 : thetaBlock 0 0 549 = 94491 :=
  thetaBlock_increment prefix0_543 ((thetaFold_eq 0 543 6).symm.trans thetaStep0_543) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_548 : (∑ i ∈ Nat.primesLE 548, approxBitsLo i) = 94491 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 548).trans prefix0_549
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_549 : thetaFold 0 549 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_551 : thetaBlock 0 0 551 = 94491 :=
  thetaBlock_increment prefix0_549 ((thetaFold_eq 0 549 2).symm.trans thetaStep0_549) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_550 : (∑ i ∈ Nat.primesLE 550, approxBitsLo i) = 94491 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 550).trans prefix0_551
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_551 : thetaFold 0 551 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_556 : thetaBlock 0 0 556 = 94491 :=
  thetaBlock_increment prefix0_551 ((thetaFold_eq 0 551 5).symm.trans thetaStep0_551) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_555 : (∑ i ∈ Nat.primesLE 555, approxBitsLo i) = 94491 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 555).trans prefix0_556
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_556 : thetaFold 0 556 5 = 1167 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_561 : thetaBlock 0 0 561 = 95658 :=
  thetaBlock_increment prefix0_556 ((thetaFold_eq 0 556 5).symm.trans thetaStep0_556) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_560 : (∑ i ∈ Nat.primesLE 560, approxBitsLo i) = 95658 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 560).trans prefix0_561
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_561 : thetaFold 0 561 8 = 1168 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_569 : thetaBlock 0 0 569 = 96826 :=
  thetaBlock_increment prefix0_561 ((thetaFold_eq 0 561 8).symm.trans thetaStep0_561) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_568 : (∑ i ∈ Nat.primesLE 568, approxBitsLo i) = 96826 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 568).trans prefix0_569
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_569 : thetaFold 0 569 2 = 1171 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_571 : thetaBlock 0 0 571 = 97997 :=
  thetaBlock_increment prefix0_569 ((thetaFold_eq 0 569 2).symm.trans thetaStep0_569) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_570 : (∑ i ∈ Nat.primesLE 570, approxBitsLo i) = 97997 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 570).trans prefix0_571
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_571 : thetaFold 0 571 3 = 1171 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_574 : thetaBlock 0 0 574 = 99168 :=
  thetaBlock_increment prefix0_571 ((thetaFold_eq 0 571 3).symm.trans thetaStep0_571) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_573 : (∑ i ∈ Nat.primesLE 573, approxBitsLo i) = 99168 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 573).trans prefix0_574
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_574 : thetaFold 0 574 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_576 : thetaBlock 0 0 576 = 99168 :=
  thetaBlock_increment prefix0_574 ((thetaFold_eq 0 574 2).symm.trans thetaStep0_574) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_575 : (∑ i ∈ Nat.primesLE 575, approxBitsLo i) = 99168 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 575).trans prefix0_576
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_576 : thetaFold 0 576 6 = 1173 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_582 : thetaBlock 0 0 582 = 100341 :=
  thetaBlock_increment prefix0_576 ((thetaFold_eq 0 576 6).symm.trans thetaStep0_576) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_581 : (∑ i ∈ Nat.primesLE 581, approxBitsLo i) = 100341 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 581).trans prefix0_582
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_582 : thetaFold 0 582 16 = 2354 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_598 : thetaBlock 0 0 598 = 102695 :=
  thetaBlock_increment prefix0_582 ((thetaFold_eq 0 582 16).symm.trans thetaStep0_582) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_597 : (∑ i ∈ Nat.primesLE 597, approxBitsLo i) = 102695 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 597).trans prefix0_598
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_598 : thetaFold 0 598 2 = 1180 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_600 : thetaBlock 0 0 600 = 103875 :=
  thetaBlock_increment prefix0_598 ((thetaFold_eq 0 598 2).symm.trans thetaStep0_598) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_599 : (∑ i ∈ Nat.primesLE 599, approxBitsLo i) = 103875 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 599).trans prefix0_600
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_600 : thetaFold 0 600 8 = 2363 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_608 : thetaBlock 0 0 608 = 106238 :=
  thetaBlock_increment prefix0_600 ((thetaFold_eq 0 600 8).symm.trans thetaStep0_600) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_607 : (∑ i ∈ Nat.primesLE 607, approxBitsLo i) = 106238 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 607).trans prefix0_608
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_608 : thetaFold 0 608 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_610 : thetaBlock 0 0 610 = 106238 :=
  thetaBlock_increment prefix0_608 ((thetaFold_eq 0 608 2).symm.trans thetaStep0_608) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_609 : (∑ i ∈ Nat.primesLE 609, approxBitsLo i) = 106238 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 609).trans prefix0_610
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_610 : thetaFold 0 610 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_611 : thetaBlock 0 0 611 = 106238 :=
  thetaBlock_increment prefix0_610 ((thetaFold_eq 0 610 1).symm.trans thetaStep0_610) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_610 : (∑ i ∈ Nat.primesLE 610, approxBitsLo i) = 106238 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 610).trans prefix0_611
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_611 : thetaFold 0 611 11 = 3556 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_622 : thetaBlock 0 0 622 = 109794 :=
  thetaBlock_increment prefix0_611 ((thetaFold_eq 0 611 11).symm.trans thetaStep0_611) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_621 : (∑ i ∈ Nat.primesLE 621, approxBitsLo i) = 109794 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 621).trans prefix0_622
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_622 : thetaFold 0 622 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_625 : thetaBlock 0 0 625 = 109794 :=
  thetaBlock_increment prefix0_622 ((thetaFold_eq 0 622 3).symm.trans thetaStep0_622) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_624 : (∑ i ∈ Nat.primesLE 624, approxBitsLo i) = 109794 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 624).trans prefix0_625
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_625 : thetaFold 0 625 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_626 : thetaBlock 0 0 626 = 109794 :=
  thetaBlock_increment prefix0_625 ((thetaFold_eq 0 625 1).symm.trans thetaStep0_625) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_625 : (∑ i ∈ Nat.primesLE 625, approxBitsLo i) = 109794 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 625).trans prefix0_626
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_626 : thetaFold 0 626 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_630 : thetaBlock 0 0 630 = 109794 :=
  thetaBlock_increment prefix0_626 ((thetaFold_eq 0 626 4).symm.trans thetaStep0_626) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_629 : (∑ i ∈ Nat.primesLE 629, approxBitsLo i) = 109794 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 629).trans prefix0_630
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_630 : thetaFold 0 630 6 = 1189 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_636 : thetaBlock 0 0 636 = 110983 :=
  thetaBlock_increment prefix0_630 ((thetaFold_eq 0 630 6).symm.trans thetaStep0_630) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_635 : (∑ i ∈ Nat.primesLE 635, approxBitsLo i) = 110983 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 635).trans prefix0_636
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_636 : thetaFold 0 636 12 = 3580 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_648 : thetaBlock 0 0 648 = 114563 :=
  thetaBlock_increment prefix0_636 ((thetaFold_eq 0 636 12).symm.trans thetaStep0_636) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_647 : (∑ i ∈ Nat.primesLE 647, approxBitsLo i) = 114563 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 647).trans prefix0_648
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_648 : thetaFold 0 648 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_651 : thetaBlock 0 0 651 = 114563 :=
  thetaBlock_increment prefix0_648 ((thetaFold_eq 0 648 3).symm.trans thetaStep0_648) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_650 : (∑ i ∈ Nat.primesLE 650, approxBitsLo i) = 114563 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 650).trans prefix0_651
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_651 : thetaFold 0 651 7 = 1196 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_658 : thetaBlock 0 0 658 = 115759 :=
  thetaBlock_increment prefix0_651 ((thetaFold_eq 0 651 7).symm.trans thetaStep0_651) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_657 : (∑ i ∈ Nat.primesLE 657, approxBitsLo i) = 115759 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 657).trans prefix0_658
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_658 : thetaFold 0 658 7 = 2395 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_665 : thetaBlock 0 0 665 = 118154 :=
  thetaBlock_increment prefix0_658 ((thetaFold_eq 0 658 7).symm.trans thetaStep0_658) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_664 : (∑ i ∈ Nat.primesLE 664, approxBitsLo i) = 118154 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 664).trans prefix0_665
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_665 : thetaFold 0 665 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_669 : thetaBlock 0 0 669 = 118154 :=
  thetaBlock_increment prefix0_665 ((thetaFold_eq 0 665 4).symm.trans thetaStep0_665) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_668 : (∑ i ∈ Nat.primesLE 668, approxBitsLo i) = 118154 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 668).trans prefix0_669
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_669 : thetaFold 0 669 7 = 1202 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_676 : thetaBlock 0 0 676 = 119356 :=
  thetaBlock_increment prefix0_669 ((thetaFold_eq 0 669 7).symm.trans thetaStep0_669) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_675 : (∑ i ∈ Nat.primesLE 675, approxBitsLo i) = 119356 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 675).trans prefix0_676
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_676 : thetaFold 0 676 2 = 1203 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_678 : thetaBlock 0 0 678 = 120559 :=
  thetaBlock_increment prefix0_676 ((thetaFold_eq 0 676 2).symm.trans thetaStep0_676) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_677 : (∑ i ∈ Nat.primesLE 677, approxBitsLo i) = 120559 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 677).trans prefix0_678
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_678 : thetaFold 0 678 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_680 : thetaBlock 0 0 680 = 120559 :=
  thetaBlock_increment prefix0_678 ((thetaFold_eq 0 678 2).symm.trans thetaStep0_678) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_679 : (∑ i ∈ Nat.primesLE 679, approxBitsLo i) = 120559 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 679).trans prefix0_680
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_680 : thetaFold 0 680 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_683 : thetaBlock 0 0 683 = 120559 :=
  thetaBlock_increment prefix0_680 ((thetaFold_eq 0 680 3).symm.trans thetaStep0_680) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_682 : (∑ i ∈ Nat.primesLE 682, approxBitsLo i) = 120559 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 682).trans prefix0_683
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_683 : thetaFold 0 683 3 = 1204 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_686 : thetaBlock 0 0 686 = 121763 :=
  thetaBlock_increment prefix0_683 ((thetaFold_eq 0 683 3).symm.trans thetaStep0_683) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_685 : (∑ i ∈ Nat.primesLE 685, approxBitsLo i) = 121763 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 685).trans prefix0_686
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_686 : thetaFold 0 686 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_689 : thetaBlock 0 0 689 = 121763 :=
  thetaBlock_increment prefix0_686 ((thetaFold_eq 0 686 3).symm.trans thetaStep0_686) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_688 : (∑ i ∈ Nat.primesLE 688, approxBitsLo i) = 121763 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 688).trans prefix0_689
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_689 : thetaFold 0 689 12 = 1206 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_701 : thetaBlock 0 0 701 = 122969 :=
  thetaBlock_increment prefix0_689 ((thetaFold_eq 0 689 12).symm.trans thetaStep0_689) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_700 : (∑ i ∈ Nat.primesLE 700, approxBitsLo i) = 122969 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 700).trans prefix0_701
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_701 : thetaFold 0 701 4 = 1209 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_705 : thetaBlock 0 0 705 = 124178 :=
  thetaBlock_increment prefix0_701 ((thetaFold_eq 0 701 4).symm.trans thetaStep0_701) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_704 : (∑ i ∈ Nat.primesLE 704, approxBitsLo i) = 124178 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 704).trans prefix0_705
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_705 : thetaFold 0 705 8 = 1211 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_713 : thetaBlock 0 0 713 = 125389 :=
  thetaBlock_increment prefix0_705 ((thetaFold_eq 0 705 8).symm.trans thetaStep0_705) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_712 : (∑ i ∈ Nat.primesLE 712, approxBitsLo i) = 125389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 712).trans prefix0_713
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_713 : thetaFold 0 713 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_715 : thetaBlock 0 0 715 = 125389 :=
  thetaBlock_increment prefix0_713 ((thetaFold_eq 0 713 2).symm.trans thetaStep0_713) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_714 : (∑ i ∈ Nat.primesLE 714, approxBitsLo i) = 125389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 714).trans prefix0_715
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_715 : thetaFold 0 715 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_717 : thetaBlock 0 0 717 = 125389 :=
  thetaBlock_increment prefix0_715 ((thetaFold_eq 0 715 2).symm.trans thetaStep0_715) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_716 : (∑ i ∈ Nat.primesLE 716, approxBitsLo i) = 125389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 716).trans prefix0_717
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_717 : thetaFold 0 717 5 = 1213 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_722 : thetaBlock 0 0 722 = 126602 :=
  thetaBlock_increment prefix0_717 ((thetaFold_eq 0 717 5).symm.trans thetaStep0_717) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_721 : (∑ i ∈ Nat.primesLE 721, approxBitsLo i) = 126602 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 721).trans prefix0_722
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_722 : thetaFold 0 722 6 = 1215 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_728 : thetaBlock 0 0 728 = 127817 :=
  thetaBlock_increment prefix0_722 ((thetaFold_eq 0 722 6).symm.trans thetaStep0_722) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_727 : (∑ i ∈ Nat.primesLE 727, approxBitsLo i) = 127817 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 727).trans prefix0_728
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_728 : thetaFold 0 728 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_733 : thetaBlock 0 0 733 = 127817 :=
  thetaBlock_increment prefix0_728 ((thetaFold_eq 0 728 5).symm.trans thetaStep0_728) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_732 : (∑ i ∈ Nat.primesLE 732, approxBitsLo i) = 127817 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 732).trans prefix0_733
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_733 : thetaFold 0 733 16 = 3657 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_749 : thetaBlock 0 0 749 = 131474 :=
  thetaBlock_increment prefix0_733 ((thetaFold_eq 0 733 16).symm.trans thetaStep0_733) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_748 : (∑ i ∈ Nat.primesLE 748, approxBitsLo i) = 131474 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 748).trans prefix0_749
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_749 : thetaFold 0 749 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_750 : thetaBlock 0 0 750 = 131474 :=
  thetaBlock_increment prefix0_749 ((thetaFold_eq 0 749 1).symm.trans thetaStep0_749) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_749 : (∑ i ∈ Nat.primesLE 749, approxBitsLo i) = 131474 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 749).trans prefix0_750
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_750 : thetaFold 0 750 5 = 1222 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_755 : thetaBlock 0 0 755 = 132696 :=
  thetaBlock_increment prefix0_750 ((thetaFold_eq 0 750 5).symm.trans thetaStep0_750) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_754 : (∑ i ∈ Nat.primesLE 754, approxBitsLo i) = 132696 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 754).trans prefix0_755
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_755 : thetaFold 0 755 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_756 : thetaBlock 0 0 756 = 132696 :=
  thetaBlock_increment prefix0_755 ((thetaFold_eq 0 755 1).symm.trans thetaStep0_755) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_755 : (∑ i ∈ Nat.primesLE 755, approxBitsLo i) = 132696 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 755).trans prefix0_756
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_756 : thetaFold 0 756 4 = 1223 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_760 : thetaBlock 0 0 760 = 133919 :=
  thetaBlock_increment prefix0_756 ((thetaFold_eq 0 756 4).symm.trans thetaStep0_756) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_759 : (∑ i ∈ Nat.primesLE 759, approxBitsLo i) = 133919 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 759).trans prefix0_760
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_760 : thetaFold 0 760 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_761 : thetaBlock 0 0 761 = 133919 :=
  thetaBlock_increment prefix0_760 ((thetaFold_eq 0 760 1).symm.trans thetaStep0_760) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_760 : (∑ i ∈ Nat.primesLE 760, approxBitsLo i) = 133919 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 760).trans prefix0_761
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_761 : thetaFold 0 761 7 = 1224 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_768 : thetaBlock 0 0 768 = 135143 :=
  thetaBlock_increment prefix0_761 ((thetaFold_eq 0 761 7).symm.trans thetaStep0_761) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_767 : (∑ i ∈ Nat.primesLE 767, approxBitsLo i) = 135143 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 767).trans prefix0_768
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_768 : thetaFold 0 768 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_769 : thetaBlock 0 0 769 = 135143 :=
  thetaBlock_increment prefix0_768 ((thetaFold_eq 0 768 1).symm.trans thetaStep0_768) rfl
end FactorialSeparation
