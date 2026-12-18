import Conjectures.ArxivProblems.FactorialSeparation.Part10

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22421 : thetaFold 1 22421 128 = 22215 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22549 : thetaBlock 1 0 22549 = 4134693 :=
  thetaBlock_increment prefix1_22421 ((thetaFold_eq 1 22421 128).symm.trans thetaStep1_22421) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22549 : thetaFold 1 22549 128 = 22225 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22677 : thetaBlock 1 0 22677 = 4156918 :=
  thetaBlock_increment prefix1_22549 ((thetaFold_eq 1 22549 128).symm.trans thetaStep1_22549) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22677 : thetaFold 1 22677 128 = 27796 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22805 : thetaBlock 1 0 22805 = 4184714 :=
  thetaBlock_increment prefix1_22677 ((thetaFold_eq 1 22677 128).symm.trans thetaStep1_22677) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22805 : thetaFold 1 22805 128 = 20395 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22933 : thetaBlock 1 0 22933 = 4205109 :=
  thetaBlock_increment prefix1_22805 ((thetaFold_eq 1 22805 128).symm.trans thetaStep1_22805) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22933 : thetaFold 1 22933 128 = 31539 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23061 : thetaBlock 1 0 23061 = 4236648 :=
  thetaBlock_increment prefix1_22933 ((thetaFold_eq 1 22933 128).symm.trans thetaStep1_22933) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23061 : thetaFold 1 23061 128 = 20417 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23189 : thetaBlock 1 0 23189 = 4257065 :=
  thetaBlock_increment prefix1_23061 ((thetaFold_eq 1 23061 128).symm.trans thetaStep1_23061) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23189 : thetaFold 1 23189 128 = 24145 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23317 : thetaBlock 1 0 23317 = 4281210 :=
  thetaBlock_increment prefix1_23189 ((thetaFold_eq 1 23189 128).symm.trans thetaStep1_23189) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23317 : thetaFold 1 23317 128 = 18591 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23445 : thetaBlock 1 0 23445 = 4299801 :=
  thetaBlock_increment prefix1_23317 ((thetaFold_eq 1 23317 128).symm.trans thetaStep1_23317) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23445 : thetaFold 1 23445 128 = 24184 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23573 : thetaBlock 1 0 23573 = 4323985 :=
  thetaBlock_increment prefix1_23445 ((thetaFold_eq 1 23445 128).symm.trans thetaStep1_23445) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23573 : thetaFold 1 23573 128 = 27917 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23701 : thetaBlock 1 0 23701 = 4351902 :=
  thetaBlock_increment prefix1_23573 ((thetaFold_eq 1 23573 128).symm.trans thetaStep1_23573) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23701 : thetaFold 1 23701 60 = 9310 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23761 : thetaBlock 1 0 23761 = 4361212 :=
  thetaBlock_increment prefix1_23701 ((thetaFold_eq 1 23701 60).symm.trans thetaStep1_23701) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_23760 : (∑ i ∈ Nat.primesLE 23760, approxBitsHi i) = 4361212 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 23760).trans prefix1_23761
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23761 : thetaFold 1 23761 128 = 27940 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_23889 : thetaBlock 1 0 23889 = 4389152 :=
  thetaBlock_increment prefix1_23761 ((thetaFold_eq 1 23761 128).symm.trans thetaStep1_23761) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_23889 : thetaFold 1 23889 128 = 24219 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24017 : thetaBlock 1 0 24017 = 4413371 :=
  thetaBlock_increment prefix1_23889 ((thetaFold_eq 1 23889 128).symm.trans thetaStep1_23889) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24017 : thetaFold 1 24017 128 = 33546 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24145 : thetaBlock 1 0 24145 = 4446917 :=
  thetaBlock_increment prefix1_24017 ((thetaFold_eq 1 24017 128).symm.trans thetaStep1_24017) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24145 : thetaFold 1 24145 128 = 20511 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24273 : thetaBlock 1 0 24273 = 4467428 :=
  thetaBlock_increment prefix1_24145 ((thetaFold_eq 1 24145 128).symm.trans thetaStep1_24145) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24273 : thetaFold 1 24273 128 = 16792 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24401 : thetaBlock 1 0 24401 = 4484220 :=
  thetaBlock_increment prefix1_24273 ((thetaFold_eq 1 24273 128).symm.trans thetaStep1_24273) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24401 : thetaFold 1 24401 128 = 24265 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24529 : thetaBlock 1 0 24529 = 4508485 :=
  thetaBlock_increment prefix1_24401 ((thetaFold_eq 1 24401 128).symm.trans thetaStep1_24401) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24529 : thetaFold 1 24529 128 = 14940 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24657 : thetaBlock 1 0 24657 = 4523425 :=
  thetaBlock_increment prefix1_24529 ((thetaFold_eq 1 24529 128).symm.trans thetaStep1_24529) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24657 : thetaFold 1 24657 128 = 22422 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24785 : thetaBlock 1 0 24785 = 4545847 :=
  thetaBlock_increment prefix1_24657 ((thetaFold_eq 1 24657 128).symm.trans thetaStep1_24657) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24785 : thetaFold 1 24785 128 = 20566 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_24913 : thetaBlock 1 0 24913 = 4566413 :=
  thetaBlock_increment prefix1_24785 ((thetaFold_eq 1 24785 128).symm.trans thetaStep1_24785) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_24913 : thetaFold 1 24913 128 = 26189 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25041 : thetaBlock 1 0 25041 = 4592602 :=
  thetaBlock_increment prefix1_24913 ((thetaFold_eq 1 24913 128).symm.trans thetaStep1_24913) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25041 : thetaFold 1 25041 128 = 20589 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25169 : thetaBlock 1 0 25169 = 4613191 :=
  thetaBlock_increment prefix1_25041 ((thetaFold_eq 1 25041 128).symm.trans thetaStep1_25041) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25169 : thetaFold 1 25169 128 = 20599 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25297 : thetaBlock 1 0 25297 = 4633790 :=
  thetaBlock_increment prefix1_25169 ((thetaFold_eq 1 25169 128).symm.trans thetaStep1_25169) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25297 : thetaFold 1 25297 128 = 28103 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25425 : thetaBlock 1 0 25425 = 4661893 :=
  thetaBlock_increment prefix1_25297 ((thetaFold_eq 1 25297 128).symm.trans thetaStep1_25297) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25425 : thetaFold 1 25425 128 = 18743 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25553 : thetaBlock 1 0 25553 = 4680636 :=
  thetaBlock_increment prefix1_25425 ((thetaFold_eq 1 25425 128).symm.trans thetaStep1_25425) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25553 : thetaFold 1 25553 128 = 30011 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25681 : thetaBlock 1 0 25681 = 4710647 :=
  thetaBlock_increment prefix1_25553 ((thetaFold_eq 1 25553 128).symm.trans thetaStep1_25553) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25681 : thetaFold 1 25681 128 = 22521 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25809 : thetaBlock 1 0 25809 = 4733168 :=
  thetaBlock_increment prefix1_25681 ((thetaFold_eq 1 25681 128).symm.trans thetaStep1_25681) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25809 : thetaFold 1 25809 128 = 22532 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_25937 : thetaBlock 1 0 25937 = 4755700 :=
  thetaBlock_increment prefix1_25809 ((thetaFold_eq 1 25809 128).symm.trans thetaStep1_25809) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_25937 : thetaFold 1 25937 128 = 24422 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26065 : thetaBlock 1 0 26065 = 4780122 :=
  thetaBlock_increment prefix1_25937 ((thetaFold_eq 1 25937 128).symm.trans thetaStep1_25937) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26065 : thetaFold 1 26065 128 = 24427 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26193 : thetaBlock 1 0 26193 = 4804549 :=
  thetaBlock_increment prefix1_26065 ((thetaFold_eq 1 26065 128).symm.trans thetaStep1_26065) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26193 : thetaFold 1 26193 128 = 24436 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26321 : thetaBlock 1 0 26321 = 4828985 :=
  thetaBlock_increment prefix1_26193 ((thetaFold_eq 1 26193 128).symm.trans thetaStep1_26193) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26321 : thetaFold 1 26321 128 = 24449 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26449 : thetaBlock 1 0 26449 = 4853434 :=
  thetaBlock_increment prefix1_26321 ((thetaFold_eq 1 26321 128).symm.trans thetaStep1_26321) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26449 : thetaFold 1 26449 128 = 20698 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26577 : thetaBlock 1 0 26577 = 4874132 :=
  thetaBlock_increment prefix1_26449 ((thetaFold_eq 1 26449 128).symm.trans thetaStep1_26449) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26577 : thetaFold 1 26577 128 = 24477 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26705 : thetaBlock 1 0 26705 = 4898609 :=
  thetaBlock_increment prefix1_26577 ((thetaFold_eq 1 26577 128).symm.trans thetaStep1_26577) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26705 : thetaFold 1 26705 78 = 16949 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26783 : thetaBlock 1 0 26783 = 4915558 :=
  thetaBlock_increment prefix1_26705 ((thetaFold_eq 1 26705 78).symm.trans thetaStep1_26705) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_26782 : (∑ i ∈ Nat.primesLE 26782, approxBitsHi i) = 4915558 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 26782).trans prefix1_26783
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26783 : thetaFold 1 26783 128 = 26380 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_26911 : thetaBlock 1 0 26911 = 4941938 :=
  thetaBlock_increment prefix1_26783 ((thetaFold_eq 1 26783 128).symm.trans thetaStep1_26783) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_26911 : thetaFold 1 26911 128 = 22623 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27039 : thetaBlock 1 0 27039 = 4964561 :=
  thetaBlock_increment prefix1_26911 ((thetaFold_eq 1 26911 128).symm.trans thetaStep1_26911) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27039 : thetaFold 1 27039 128 = 22633 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27167 : thetaBlock 1 0 27167 = 4987194 :=
  thetaBlock_increment prefix1_27039 ((thetaFold_eq 1 27039 128).symm.trans thetaStep1_27039) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27167 : thetaFold 1 27167 128 = 22644 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27295 : thetaBlock 1 0 27295 = 5009838 :=
  thetaBlock_increment prefix1_27167 ((thetaFold_eq 1 27167 128).symm.trans thetaStep1_27167) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27295 : thetaFold 1 27295 128 = 15099 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27423 : thetaBlock 1 0 27423 = 5024937 :=
  thetaBlock_increment prefix1_27295 ((thetaFold_eq 1 27295 128).symm.trans thetaStep1_27295) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27423 : thetaFold 1 27423 128 = 24548 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27551 : thetaBlock 1 0 27551 = 5049485 :=
  thetaBlock_increment prefix1_27423 ((thetaFold_eq 1 27423 128).symm.trans thetaStep1_27423) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27551 : thetaFold 1 27551 128 = 17003 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27679 : thetaBlock 1 0 27679 = 5066488 :=
  thetaBlock_increment prefix1_27551 ((thetaFold_eq 1 27551 128).symm.trans thetaStep1_27551) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27679 : thetaFold 1 27679 128 = 34025 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27807 : thetaBlock 1 0 27807 = 5100513 :=
  thetaBlock_increment prefix1_27679 ((thetaFold_eq 1 27679 128).symm.trans thetaStep1_27679) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27807 : thetaFold 1 27807 128 = 20803 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_27935 : thetaBlock 1 0 27935 = 5121316 :=
  thetaBlock_increment prefix1_27807 ((thetaFold_eq 1 27807 128).symm.trans thetaStep1_27807) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_27935 : thetaFold 1 27935 128 = 26490 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28063 : thetaBlock 1 0 28063 = 5147806 :=
  thetaBlock_increment prefix1_27935 ((thetaFold_eq 1 27935 128).symm.trans thetaStep1_27935) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28063 : thetaFold 1 28063 128 = 22716 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28191 : thetaBlock 1 0 28191 = 5170522 :=
  thetaBlock_increment prefix1_28063 ((thetaFold_eq 1 28063 128).symm.trans thetaStep1_28063) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28191 : thetaFold 1 28191 128 = 20827 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28319 : thetaBlock 1 0 28319 = 5191349 :=
  thetaBlock_increment prefix1_28191 ((thetaFold_eq 1 28191 128).symm.trans thetaStep1_28191) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28319 : thetaFold 1 28319 128 = 20837 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28447 : thetaBlock 1 0 28447 = 5212186 :=
  thetaBlock_increment prefix1_28319 ((thetaFold_eq 1 28319 128).symm.trans thetaStep1_28319) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28447 : thetaFold 1 28447 128 = 26535 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28575 : thetaBlock 1 0 28575 = 5238721 :=
  thetaBlock_increment prefix1_28447 ((thetaFold_eq 1 28447 128).symm.trans thetaStep1_28447) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28575 : thetaFold 1 28575 128 = 32234 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28703 : thetaBlock 1 0 28703 = 5270955 :=
  thetaBlock_increment prefix1_28575 ((thetaFold_eq 1 28575 128).symm.trans thetaStep1_28575) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28703 : thetaFold 1 28703 128 = 24661 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28831 : thetaBlock 1 0 28831 = 5295616 :=
  thetaBlock_increment prefix1_28703 ((thetaFold_eq 1 28703 128).symm.trans thetaStep1_28703) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28831 : thetaFold 1 28831 128 = 22766 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_28959 : thetaBlock 1 0 28959 = 5318382 :=
  thetaBlock_increment prefix1_28831 ((thetaFold_eq 1 28831 128).symm.trans thetaStep1_28831) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_28959 : thetaFold 1 28959 128 = 20881 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29087 : thetaBlock 1 0 29087 = 5339263 :=
  thetaBlock_increment prefix1_28959 ((thetaFold_eq 1 28959 128).symm.trans thetaStep1_28959) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29087 : thetaFold 1 29087 128 = 26590 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29215 : thetaBlock 1 0 29215 = 5365853 :=
  thetaBlock_increment prefix1_29087 ((thetaFold_eq 1 29087 128).symm.trans thetaStep1_29087) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29215 : thetaFold 1 29215 128 = 22803 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29343 : thetaBlock 1 0 29343 = 5388656 :=
  thetaBlock_increment prefix1_29215 ((thetaFold_eq 1 29215 128).symm.trans thetaStep1_29215) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29343 : thetaFold 1 29343 128 = 24715 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29471 : thetaBlock 1 0 29471 = 5413371 :=
  thetaBlock_increment prefix1_29343 ((thetaFold_eq 1 29343 128).symm.trans thetaStep1_29343) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29471 : thetaFold 1 29471 128 = 20922 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29599 : thetaBlock 1 0 29599 = 5434293 :=
  thetaBlock_increment prefix1_29471 ((thetaFold_eq 1 29471 128).symm.trans thetaStep1_29471) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29599 : thetaFold 1 29599 128 = 20924 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29727 : thetaBlock 1 0 29727 = 5455217 :=
  thetaBlock_increment prefix1_29599 ((thetaFold_eq 1 29599 128).symm.trans thetaStep1_29599) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29727 : thetaFold 1 29727 128 = 19033 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29855 : thetaBlock 1 0 29855 = 5474250 :=
  thetaBlock_increment prefix1_29727 ((thetaFold_eq 1 29727 128).symm.trans thetaStep1_29727) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29855 : thetaFold 1 29855 128 = 19041 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_29983 : thetaBlock 1 0 29983 = 5493291 :=
  thetaBlock_increment prefix1_29855 ((thetaFold_eq 1 29855 128).symm.trans thetaStep1_29855) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_29983 : thetaFold 1 29983 17 = 3810 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_30000 : thetaBlock 1 0 30000 = 5497101 :=
  thetaBlock_increment prefix1_29983 ((thetaFold_eq 1 29983 17).symm.trans thetaStep1_29983) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_29999 : (∑ i ∈ Nat.primesLE 29999, approxBitsHi i) = 5497101 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 29999).trans prefix1_30000
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2500 : higherBoxPass 2500 2542 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2500/2 = 1250 by rfl, show 2500/3 = 833 by rfl, show 2500/4 = 625 by rfl, show 2500/5 = 500 by rfl, show 2500/6 = 416 by rfl, show 2500/7 = 357 by rfl, show 2500/8 = 312 by rfl, show 2500/9 = 277 by rfl, show 2500/10 = 250 by rfl]
  rw [thetaCut1_2542, thetaCut0_1250, thetaCut0_833, thetaCut0_625, thetaCut0_500, thetaCut0_416, thetaCut0_357, thetaCut0_312, thetaCut0_277, thetaCut0_250]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2543 : higherBoxPass 2543 2590 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2543/2 = 1271 by rfl, show 2543/3 = 847 by rfl, show 2543/4 = 635 by rfl, show 2543/5 = 508 by rfl, show 2543/6 = 423 by rfl, show 2543/7 = 363 by rfl, show 2543/8 = 317 by rfl, show 2543/9 = 282 by rfl, show 2543/10 = 254 by rfl]
  rw [thetaCut1_2590, thetaCut0_1271, thetaCut0_847, thetaCut0_635, thetaCut0_508, thetaCut0_423, thetaCut0_363, thetaCut0_317, thetaCut0_282, thetaCut0_254]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2591 : higherBoxPass 2591 2658 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2591/2 = 1295 by rfl, show 2591/3 = 863 by rfl, show 2591/4 = 647 by rfl, show 2591/5 = 518 by rfl, show 2591/6 = 431 by rfl, show 2591/7 = 370 by rfl, show 2591/8 = 323 by rfl, show 2591/9 = 287 by rfl, show 2591/10 = 259 by rfl]
  rw [thetaCut1_2658, thetaCut0_1295, thetaCut0_863, thetaCut0_647, thetaCut0_518, thetaCut0_431, thetaCut0_370, thetaCut0_323, thetaCut0_287, thetaCut0_259]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2659 : higherBoxPass 2659 2710 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2659/2 = 1329 by rfl, show 2659/3 = 886 by rfl, show 2659/4 = 664 by rfl, show 2659/5 = 531 by rfl, show 2659/6 = 443 by rfl, show 2659/7 = 379 by rfl, show 2659/8 = 332 by rfl, show 2659/9 = 295 by rfl, show 2659/10 = 265 by rfl]
  rw [thetaCut1_2710, thetaCut0_1329, thetaCut0_886, thetaCut0_664, thetaCut0_531, thetaCut0_443, thetaCut0_379, thetaCut0_332, thetaCut0_295, thetaCut0_265]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2711 : higherBoxPass 2711 2752 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2711/2 = 1355 by rfl, show 2711/3 = 903 by rfl, show 2711/4 = 677 by rfl, show 2711/5 = 542 by rfl, show 2711/6 = 451 by rfl, show 2711/7 = 387 by rfl, show 2711/8 = 338 by rfl, show 2711/9 = 301 by rfl, show 2711/10 = 271 by rfl]
  rw [thetaCut1_2752, thetaCut0_1355, thetaCut0_903, thetaCut0_677, thetaCut0_542, thetaCut0_451, thetaCut0_387, thetaCut0_338, thetaCut0_301, thetaCut0_271]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2753 : higherBoxPass 2753 2800 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2753/2 = 1376 by rfl, show 2753/3 = 917 by rfl, show 2753/4 = 688 by rfl, show 2753/5 = 550 by rfl, show 2753/6 = 458 by rfl, show 2753/7 = 393 by rfl, show 2753/8 = 344 by rfl, show 2753/9 = 305 by rfl, show 2753/10 = 275 by rfl]
  rw [thetaCut1_2800, thetaCut0_1376, thetaCut0_917, thetaCut0_688, thetaCut0_550, thetaCut0_458, thetaCut0_393, thetaCut0_344, thetaCut0_305, thetaCut0_275]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2801 : higherBoxPass 2801 2850 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2801/2 = 1400 by rfl, show 2801/3 = 933 by rfl, show 2801/4 = 700 by rfl, show 2801/5 = 560 by rfl, show 2801/6 = 466 by rfl, show 2801/7 = 400 by rfl, show 2801/8 = 350 by rfl, show 2801/9 = 311 by rfl, show 2801/10 = 280 by rfl]
  rw [thetaCut1_2850, thetaCut0_1400, thetaCut0_933, thetaCut0_700, thetaCut0_560, thetaCut0_466, thetaCut0_400, thetaCut0_350, thetaCut0_311, thetaCut0_280]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2851 : higherBoxPass 2851 2908 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2851/2 = 1425 by rfl, show 2851/3 = 950 by rfl, show 2851/4 = 712 by rfl, show 2851/5 = 570 by rfl, show 2851/6 = 475 by rfl, show 2851/7 = 407 by rfl, show 2851/8 = 356 by rfl, show 2851/9 = 316 by rfl, show 2851/10 = 285 by rfl]
  rw [thetaCut1_2908, thetaCut0_1425, thetaCut0_950, thetaCut0_712, thetaCut0_570, thetaCut0_475, thetaCut0_407, thetaCut0_356, thetaCut0_316, thetaCut0_285]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2909 : higherBoxPass 2909 2998 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2909/2 = 1454 by rfl, show 2909/3 = 969 by rfl, show 2909/4 = 727 by rfl, show 2909/5 = 581 by rfl, show 2909/6 = 484 by rfl, show 2909/7 = 415 by rfl, show 2909/8 = 363 by rfl, show 2909/9 = 323 by rfl, show 2909/10 = 290 by rfl]
  rw [thetaCut1_2998, thetaCut0_1454, thetaCut0_969, thetaCut0_727, thetaCut0_581, thetaCut0_484, thetaCut0_415, thetaCut0_363, thetaCut0_323, thetaCut0_290]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass2999 : higherBoxPass 2999 3108 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 2999/2 = 1499 by rfl, show 2999/3 = 999 by rfl, show 2999/4 = 749 by rfl, show 2999/5 = 599 by rfl, show 2999/6 = 499 by rfl, show 2999/7 = 428 by rfl, show 2999/8 = 374 by rfl, show 2999/9 = 333 by rfl, show 2999/10 = 299 by rfl]
  rw [thetaCut1_3108, thetaCut0_1499, thetaCut0_999, thetaCut0_749, thetaCut0_599, thetaCut0_499, thetaCut0_428, thetaCut0_374, thetaCut0_333, thetaCut0_299]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass3109 : higherBoxPass 3109 3252 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 3109/2 = 1554 by rfl, show 3109/3 = 1036 by rfl, show 3109/4 = 777 by rfl, show 3109/5 = 621 by rfl, show 3109/6 = 518 by rfl, show 3109/7 = 444 by rfl, show 3109/8 = 388 by rfl, show 3109/9 = 345 by rfl, show 3109/10 = 310 by rfl]
  rw [thetaCut1_3252, thetaCut0_1554, thetaCut0_1036, thetaCut0_777, thetaCut0_621, thetaCut0_518, thetaCut0_444, thetaCut0_388, thetaCut0_345, thetaCut0_310]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass3253 : higherBoxPass 3253 3412 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 3253/2 = 1626 by rfl, show 3253/3 = 1084 by rfl, show 3253/4 = 813 by rfl, show 3253/5 = 650 by rfl, show 3253/6 = 542 by rfl, show 3253/7 = 464 by rfl, show 3253/8 = 406 by rfl, show 3253/9 = 361 by rfl, show 3253/10 = 325 by rfl]
  rw [thetaCut1_3412, thetaCut0_1626, thetaCut0_1084, thetaCut0_813, thetaCut0_650, thetaCut0_542, thetaCut0_464, thetaCut0_406, thetaCut0_361, thetaCut0_325]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass3413 : higherBoxPass 3413 3582 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 3413/2 = 1706 by rfl, show 3413/3 = 1137 by rfl, show 3413/4 = 853 by rfl, show 3413/5 = 682 by rfl, show 3413/6 = 568 by rfl, show 3413/7 = 487 by rfl, show 3413/8 = 426 by rfl, show 3413/9 = 379 by rfl, show 3413/10 = 341 by rfl]
  rw [thetaCut1_3582, thetaCut0_1706, thetaCut0_1137, thetaCut0_853, thetaCut0_682, thetaCut0_568, thetaCut0_487, thetaCut0_426, thetaCut0_379, thetaCut0_341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass3583 : higherBoxPass 3583 3778 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 3583/2 = 1791 by rfl, show 3583/3 = 1194 by rfl, show 3583/4 = 895 by rfl, show 3583/5 = 716 by rfl, show 3583/6 = 597 by rfl, show 3583/7 = 511 by rfl, show 3583/8 = 447 by rfl, show 3583/9 = 398 by rfl, show 3583/10 = 358 by rfl]
  rw [thetaCut1_3778, thetaCut0_1791, thetaCut0_1194, thetaCut0_895, thetaCut0_716, thetaCut0_597, thetaCut0_511, thetaCut0_447, thetaCut0_398, thetaCut0_358]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass3779 : higherBoxPass 3779 4012 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 3779/2 = 1889 by rfl, show 3779/3 = 1259 by rfl, show 3779/4 = 944 by rfl, show 3779/5 = 755 by rfl, show 3779/6 = 629 by rfl, show 3779/7 = 539 by rfl, show 3779/8 = 472 by rfl, show 3779/9 = 419 by rfl, show 3779/10 = 377 by rfl]
  rw [thetaCut1_4012, thetaCut0_1889, thetaCut0_1259, thetaCut0_944, thetaCut0_755, thetaCut0_629, thetaCut0_539, thetaCut0_472, thetaCut0_419, thetaCut0_377]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass4013 : higherBoxPass 4013 4272 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 4013/2 = 2006 by rfl, show 4013/3 = 1337 by rfl, show 4013/4 = 1003 by rfl, show 4013/5 = 802 by rfl, show 4013/6 = 668 by rfl, show 4013/7 = 573 by rfl, show 4013/8 = 501 by rfl, show 4013/9 = 445 by rfl, show 4013/10 = 401 by rfl]
  rw [thetaCut1_4272, thetaCut0_2006, thetaCut0_1337, thetaCut0_1003, thetaCut0_802, thetaCut0_668, thetaCut0_573, thetaCut0_501, thetaCut0_445, thetaCut0_401]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass4273 : higherBoxPass 4273 4602 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 4273/2 = 2136 by rfl, show 4273/3 = 1424 by rfl, show 4273/4 = 1068 by rfl, show 4273/5 = 854 by rfl, show 4273/6 = 712 by rfl, show 4273/7 = 610 by rfl, show 4273/8 = 534 by rfl, show 4273/9 = 474 by rfl, show 4273/10 = 427 by rfl]
  rw [thetaCut1_4602, thetaCut0_2136, thetaCut0_1424, thetaCut0_1068, thetaCut0_854, thetaCut0_712, thetaCut0_610, thetaCut0_534, thetaCut0_474, thetaCut0_427]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass4603 : higherBoxPass 4603 4998 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 4603/2 = 2301 by rfl, show 4603/3 = 1534 by rfl, show 4603/4 = 1150 by rfl, show 4603/5 = 920 by rfl, show 4603/6 = 767 by rfl, show 4603/7 = 657 by rfl, show 4603/8 = 575 by rfl, show 4603/9 = 511 by rfl, show 4603/10 = 460 by rfl]
  rw [thetaCut1_4998, thetaCut0_2301, thetaCut0_1534, thetaCut0_1150, thetaCut0_920, thetaCut0_767, thetaCut0_657, thetaCut0_575, thetaCut0_511, thetaCut0_460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass4999 : higherBoxPass 4999 5482 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 4999/2 = 2499 by rfl, show 4999/3 = 1666 by rfl, show 4999/4 = 1249 by rfl, show 4999/5 = 999 by rfl, show 4999/6 = 833 by rfl, show 4999/7 = 714 by rfl, show 4999/8 = 624 by rfl, show 4999/9 = 555 by rfl, show 4999/10 = 499 by rfl]
  rw [thetaCut1_5482, thetaCut0_2499, thetaCut0_1666, thetaCut0_1249, thetaCut0_999, thetaCut0_833, thetaCut0_714, thetaCut0_624, thetaCut0_555, thetaCut0_499]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass5483 : higherBoxPass 5483 6078 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 5483/2 = 2741 by rfl, show 5483/3 = 1827 by rfl, show 5483/4 = 1370 by rfl, show 5483/5 = 1096 by rfl, show 5483/6 = 913 by rfl, show 5483/7 = 783 by rfl, show 5483/8 = 685 by rfl, show 5483/9 = 609 by rfl, show 5483/10 = 548 by rfl]
  rw [thetaCut1_6078, thetaCut0_2741, thetaCut0_1827, thetaCut0_1370, thetaCut0_1096, thetaCut0_913, thetaCut0_783, thetaCut0_685, thetaCut0_609, thetaCut0_548]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass6079 : higherBoxPass 6079 6792 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 6079/2 = 3039 by rfl, show 6079/3 = 2026 by rfl, show 6079/4 = 1519 by rfl, show 6079/5 = 1215 by rfl, show 6079/6 = 1013 by rfl, show 6079/7 = 868 by rfl, show 6079/8 = 759 by rfl, show 6079/9 = 675 by rfl, show 6079/10 = 607 by rfl]
  rw [thetaCut1_6792, thetaCut0_3039, thetaCut0_2026, thetaCut0_1519, thetaCut0_1215, thetaCut0_1013, thetaCut0_868, thetaCut0_759, thetaCut0_675, thetaCut0_607]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass6793 : higherBoxPass 6793 7686 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 6793/2 = 3396 by rfl, show 6793/3 = 2264 by rfl, show 6793/4 = 1698 by rfl, show 6793/5 = 1358 by rfl, show 6793/6 = 1132 by rfl, show 6793/7 = 970 by rfl, show 6793/8 = 849 by rfl, show 6793/9 = 754 by rfl, show 6793/10 = 679 by rfl]
  rw [thetaCut1_7686, thetaCut0_3396, thetaCut0_2264, thetaCut0_1698, thetaCut0_1358, thetaCut0_1132, thetaCut0_970, thetaCut0_849, thetaCut0_754, thetaCut0_679]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass7687 : higherBoxPass 7687 8820 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 7687/2 = 3843 by rfl, show 7687/3 = 2562 by rfl, show 7687/4 = 1921 by rfl, show 7687/5 = 1537 by rfl, show 7687/6 = 1281 by rfl, show 7687/7 = 1098 by rfl, show 7687/8 = 960 by rfl, show 7687/9 = 854 by rfl, show 7687/10 = 768 by rfl]
  rw [thetaCut1_8820, thetaCut0_3843, thetaCut0_2562, thetaCut0_1921, thetaCut0_1537, thetaCut0_1281, thetaCut0_1098, thetaCut0_960, thetaCut0_854, thetaCut0_768]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherPass8821 : higherBoxPass 8821 9999 := by
  unfold higherBoxPass higherBoxUpperRat
  simp only [show 8821/2 = 4410 by rfl, show 8821/3 = 2940 by rfl, show 8821/4 = 2205 by rfl, show 8821/5 = 1764 by rfl, show 8821/6 = 1470 by rfl, show 8821/7 = 1260 by rfl, show 8821/8 = 1102 by rfl, show 8821/9 = 980 by rfl, show 8821/10 = 882 by rfl]
  rw [thetaCut1_9999, thetaCut0_4410, thetaCut0_2940, thetaCut0_2205, thetaCut0_1764, thetaCut0_1470, thetaCut0_1260, thetaCut0_1102, thetaCut0_980, thetaCut0_882]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem higherBoxCertificate (n : ℕ) (hn : 2500 ≤ n) (hhi : n < 10000) :
    weightedFactorial .higher n.factorial + 2 * Real.log n + 22 <
      (946/10000:ℝ) * Real.log (n.factorial:ℝ) := by
  by_cases h2542 : n ≤ 2542
  · exact higherBox_gap (lo:=2500) (hi:=2542) (by decide) (by omega) (by omega) higherPass2500
  by_cases h2590 : n ≤ 2590
  · exact higherBox_gap (lo:=2543) (hi:=2590) (by decide) (by omega) (by omega) higherPass2543
  by_cases h2658 : n ≤ 2658
  · exact higherBox_gap (lo:=2591) (hi:=2658) (by decide) (by omega) (by omega) higherPass2591
  by_cases h2710 : n ≤ 2710
  · exact higherBox_gap (lo:=2659) (hi:=2710) (by decide) (by omega) (by omega) higherPass2659
  by_cases h2752 : n ≤ 2752
  · exact higherBox_gap (lo:=2711) (hi:=2752) (by decide) (by omega) (by omega) higherPass2711
  by_cases h2800 : n ≤ 2800
  · exact higherBox_gap (lo:=2753) (hi:=2800) (by decide) (by omega) (by omega) higherPass2753
  by_cases h2850 : n ≤ 2850
  · exact higherBox_gap (lo:=2801) (hi:=2850) (by decide) (by omega) (by omega) higherPass2801
  by_cases h2908 : n ≤ 2908
  · exact higherBox_gap (lo:=2851) (hi:=2908) (by decide) (by omega) (by omega) higherPass2851
  by_cases h2998 : n ≤ 2998
  · exact higherBox_gap (lo:=2909) (hi:=2998) (by decide) (by omega) (by omega) higherPass2909
  by_cases h3108 : n ≤ 3108
  · exact higherBox_gap (lo:=2999) (hi:=3108) (by decide) (by omega) (by omega) higherPass2999
  by_cases h3252 : n ≤ 3252
  · exact higherBox_gap (lo:=3109) (hi:=3252) (by decide) (by omega) (by omega) higherPass3109
  by_cases h3412 : n ≤ 3412
  · exact higherBox_gap (lo:=3253) (hi:=3412) (by decide) (by omega) (by omega) higherPass3253
  by_cases h3582 : n ≤ 3582
  · exact higherBox_gap (lo:=3413) (hi:=3582) (by decide) (by omega) (by omega) higherPass3413
  by_cases h3778 : n ≤ 3778
  · exact higherBox_gap (lo:=3583) (hi:=3778) (by decide) (by omega) (by omega) higherPass3583
  by_cases h4012 : n ≤ 4012
  · exact higherBox_gap (lo:=3779) (hi:=4012) (by decide) (by omega) (by omega) higherPass3779
  by_cases h4272 : n ≤ 4272
  · exact higherBox_gap (lo:=4013) (hi:=4272) (by decide) (by omega) (by omega) higherPass4013
  by_cases h4602 : n ≤ 4602
  · exact higherBox_gap (lo:=4273) (hi:=4602) (by decide) (by omega) (by omega) higherPass4273
  by_cases h4998 : n ≤ 4998
  · exact higherBox_gap (lo:=4603) (hi:=4998) (by decide) (by omega) (by omega) higherPass4603
  by_cases h5482 : n ≤ 5482
  · exact higherBox_gap (lo:=4999) (hi:=5482) (by decide) (by omega) (by omega) higherPass4999
  by_cases h6078 : n ≤ 6078
  · exact higherBox_gap (lo:=5483) (hi:=6078) (by decide) (by omega) (by omega) higherPass5483
  by_cases h6792 : n ≤ 6792
  · exact higherBox_gap (lo:=6079) (hi:=6792) (by decide) (by omega) (by omega) higherPass6079
  by_cases h7686 : n ≤ 7686
  · exact higherBox_gap (lo:=6793) (hi:=7686) (by decide) (by omega) (by omega) higherPass6793
  by_cases h8820 : n ≤ 8820
  · exact higherBox_gap (lo:=7687) (hi:=8820) (by decide) (by omega) (by omega) higherPass7687
  exact higherBox_gap (lo:=8821) (hi:=9999) (by decide) (by omega) (by omega) higherPass8821
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7000 : squareBoxPass 7000 7042 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7000/2 = 3500 by rfl, show 7000/3 = 2333 by rfl, show 7000/4 = 1750 by rfl, show 7000/5 = 1400 by rfl, show 7000/6 = 1166 by rfl, show 7000/7 = 1000 by rfl, show 7000/8 = 875 by rfl, show 7000/9 = 777 by rfl, show 7000/10 = 700 by rfl]
  rw [thetaCut1_7042, thetaCut0_3500, thetaCut0_2333, thetaCut0_1750, thetaCut0_1400, thetaCut0_1166, thetaCut0_1000, thetaCut0_875, thetaCut0_777, thetaCut0_700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7043 : squareBoxPass 7043 7120 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7043/2 = 3521 by rfl, show 7043/3 = 2347 by rfl, show 7043/4 = 1760 by rfl, show 7043/5 = 1408 by rfl, show 7043/6 = 1173 by rfl, show 7043/7 = 1006 by rfl, show 7043/8 = 880 by rfl, show 7043/9 = 782 by rfl, show 7043/10 = 704 by rfl]
  rw [thetaCut1_7120, thetaCut0_3521, thetaCut0_2347, thetaCut0_1760, thetaCut0_1408, thetaCut0_1173, thetaCut0_1006, thetaCut0_880, thetaCut0_782, thetaCut0_704]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7121 : squareBoxPass 7121 7212 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7121/2 = 3560 by rfl, show 7121/3 = 2373 by rfl, show 7121/4 = 1780 by rfl, show 7121/5 = 1424 by rfl, show 7121/6 = 1186 by rfl, show 7121/7 = 1017 by rfl, show 7121/8 = 890 by rfl, show 7121/9 = 791 by rfl, show 7121/10 = 712 by rfl]
  rw [thetaCut1_7212, thetaCut0_3560, thetaCut0_2373, thetaCut0_1780, thetaCut0_1424, thetaCut0_1186, thetaCut0_1017, thetaCut0_890, thetaCut0_791, thetaCut0_712]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7213 : squareBoxPass 7213 7320 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7213/2 = 3606 by rfl, show 7213/3 = 2404 by rfl, show 7213/4 = 1803 by rfl, show 7213/5 = 1442 by rfl, show 7213/6 = 1202 by rfl, show 7213/7 = 1030 by rfl, show 7213/8 = 901 by rfl, show 7213/9 = 801 by rfl, show 7213/10 = 721 by rfl]
  rw [thetaCut1_7320, thetaCut0_3606, thetaCut0_2404, thetaCut0_1803, thetaCut0_1442, thetaCut0_1202, thetaCut0_1030, thetaCut0_901, thetaCut0_801, thetaCut0_721]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7321 : squareBoxPass 7321 7480 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7321/2 = 3660 by rfl, show 7321/3 = 2440 by rfl, show 7321/4 = 1830 by rfl, show 7321/5 = 1464 by rfl, show 7321/6 = 1220 by rfl, show 7321/7 = 1045 by rfl, show 7321/8 = 915 by rfl, show 7321/9 = 813 by rfl, show 7321/10 = 732 by rfl]
  rw [thetaCut1_7480, thetaCut0_3660, thetaCut0_2440, thetaCut0_1830, thetaCut0_1464, thetaCut0_1220, thetaCut0_1045, thetaCut0_915, thetaCut0_813, thetaCut0_732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7481 : squareBoxPass 7481 7606 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7481/2 = 3740 by rfl, show 7481/3 = 2493 by rfl, show 7481/4 = 1870 by rfl, show 7481/5 = 1496 by rfl, show 7481/6 = 1246 by rfl, show 7481/7 = 1068 by rfl, show 7481/8 = 935 by rfl, show 7481/9 = 831 by rfl, show 7481/10 = 748 by rfl]
  rw [thetaCut1_7606, thetaCut0_3740, thetaCut0_2493, thetaCut0_1870, thetaCut0_1496, thetaCut0_1246, thetaCut0_1068, thetaCut0_935, thetaCut0_831, thetaCut0_748]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7607 : squareBoxPass 7607 7740 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7607/2 = 3803 by rfl, show 7607/3 = 2535 by rfl, show 7607/4 = 1901 by rfl, show 7607/5 = 1521 by rfl, show 7607/6 = 1267 by rfl, show 7607/7 = 1086 by rfl, show 7607/8 = 950 by rfl, show 7607/9 = 845 by rfl, show 7607/10 = 760 by rfl]
  rw [thetaCut1_7740, thetaCut0_3803, thetaCut0_2535, thetaCut0_1901, thetaCut0_1521, thetaCut0_1267, thetaCut0_1086, thetaCut0_950, thetaCut0_845, thetaCut0_760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7741 : squareBoxPass 7741 7906 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7741/2 = 3870 by rfl, show 7741/3 = 2580 by rfl, show 7741/4 = 1935 by rfl, show 7741/5 = 1548 by rfl, show 7741/6 = 1290 by rfl, show 7741/7 = 1105 by rfl, show 7741/8 = 967 by rfl, show 7741/9 = 860 by rfl, show 7741/10 = 774 by rfl]
  rw [thetaCut1_7906, thetaCut0_3870, thetaCut0_2580, thetaCut0_1935, thetaCut0_1548, thetaCut0_1290, thetaCut0_1105, thetaCut0_967, thetaCut0_860, thetaCut0_774]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass7907 : squareBoxPass 7907 8110 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 7907/2 = 3953 by rfl, show 7907/3 = 2635 by rfl, show 7907/4 = 1976 by rfl, show 7907/5 = 1581 by rfl, show 7907/6 = 1317 by rfl, show 7907/7 = 1129 by rfl, show 7907/8 = 988 by rfl, show 7907/9 = 878 by rfl, show 7907/10 = 790 by rfl]
  rw [thetaCut1_8110, thetaCut0_3953, thetaCut0_2635, thetaCut0_1976, thetaCut0_1581, thetaCut0_1317, thetaCut0_1129, thetaCut0_988, thetaCut0_878, thetaCut0_790]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass8111 : squareBoxPass 8111 8328 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 8111/2 = 4055 by rfl, show 8111/3 = 2703 by rfl, show 8111/4 = 2027 by rfl, show 8111/5 = 1622 by rfl, show 8111/6 = 1351 by rfl, show 8111/7 = 1158 by rfl, show 8111/8 = 1013 by rfl, show 8111/9 = 901 by rfl, show 8111/10 = 811 by rfl]
  rw [thetaCut1_8328, thetaCut0_4055, thetaCut0_2703, thetaCut0_2027, thetaCut0_1622, thetaCut0_1351, thetaCut0_1158, thetaCut0_1013, thetaCut0_901, thetaCut0_811]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass8329 : squareBoxPass 8329 8608 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 8329/2 = 4164 by rfl, show 8329/3 = 2776 by rfl, show 8329/4 = 2082 by rfl, show 8329/5 = 1665 by rfl, show 8329/6 = 1388 by rfl, show 8329/7 = 1189 by rfl, show 8329/8 = 1041 by rfl, show 8329/9 = 925 by rfl, show 8329/10 = 832 by rfl]
  rw [thetaCut1_8608, thetaCut0_4164, thetaCut0_2776, thetaCut0_2082, thetaCut0_1665, thetaCut0_1388, thetaCut0_1189, thetaCut0_1041, thetaCut0_925, thetaCut0_832]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass8609 : squareBoxPass 8609 8886 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 8609/2 = 4304 by rfl, show 8609/3 = 2869 by rfl, show 8609/4 = 2152 by rfl, show 8609/5 = 1721 by rfl, show 8609/6 = 1434 by rfl, show 8609/7 = 1229 by rfl, show 8609/8 = 1076 by rfl, show 8609/9 = 956 by rfl, show 8609/10 = 860 by rfl]
  rw [thetaCut1_8886, thetaCut0_4304, thetaCut0_2869, thetaCut0_2152, thetaCut0_1721, thetaCut0_1434, thetaCut0_1229, thetaCut0_1076, thetaCut0_956, thetaCut0_860]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass8887 : squareBoxPass 8887 9198 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 8887/2 = 4443 by rfl, show 8887/3 = 2962 by rfl, show 8887/4 = 2221 by rfl, show 8887/5 = 1777 by rfl, show 8887/6 = 1481 by rfl, show 8887/7 = 1269 by rfl, show 8887/8 = 1110 by rfl, show 8887/9 = 987 by rfl, show 8887/10 = 888 by rfl]
  rw [thetaCut1_9198, thetaCut0_4443, thetaCut0_2962, thetaCut0_2221, thetaCut0_1777, thetaCut0_1481, thetaCut0_1269, thetaCut0_1110, thetaCut0_987, thetaCut0_888]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass9199 : squareBoxPass 9199 9520 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 9199/2 = 4599 by rfl, show 9199/3 = 3066 by rfl, show 9199/4 = 2299 by rfl, show 9199/5 = 1839 by rfl, show 9199/6 = 1533 by rfl, show 9199/7 = 1314 by rfl, show 9199/8 = 1149 by rfl, show 9199/9 = 1022 by rfl, show 9199/10 = 919 by rfl]
  rw [thetaCut1_9520, thetaCut0_4599, thetaCut0_3066, thetaCut0_2299, thetaCut0_1839, thetaCut0_1533, thetaCut0_1314, thetaCut0_1149, thetaCut0_1022, thetaCut0_919]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass9521 : squareBoxPass 9521 9870 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 9521/2 = 4760 by rfl, show 9521/3 = 3173 by rfl, show 9521/4 = 2380 by rfl, show 9521/5 = 1904 by rfl, show 9521/6 = 1586 by rfl, show 9521/7 = 1360 by rfl, show 9521/8 = 1190 by rfl, show 9521/9 = 1057 by rfl, show 9521/10 = 952 by rfl]
  rw [thetaCut1_9870, thetaCut0_4760, thetaCut0_3173, thetaCut0_2380, thetaCut0_1904, thetaCut0_1586, thetaCut0_1360, thetaCut0_1190, thetaCut0_1057, thetaCut0_952]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass9871 : squareBoxPass 9871 10272 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 9871/2 = 4935 by rfl, show 9871/3 = 3290 by rfl, show 9871/4 = 2467 by rfl, show 9871/5 = 1974 by rfl, show 9871/6 = 1645 by rfl, show 9871/7 = 1410 by rfl, show 9871/8 = 1233 by rfl, show 9871/9 = 1096 by rfl, show 9871/10 = 987 by rfl]
  rw [thetaCut1_10272, thetaCut0_4935, thetaCut0_3290, thetaCut0_2467, thetaCut0_1974, thetaCut0_1645, thetaCut0_1410, thetaCut0_1233, thetaCut0_1096, thetaCut0_987]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass10273 : squareBoxPass 10273 10752 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 10273/2 = 5136 by rfl, show 10273/3 = 3424 by rfl, show 10273/4 = 2568 by rfl, show 10273/5 = 2054 by rfl, show 10273/6 = 1712 by rfl, show 10273/7 = 1467 by rfl, show 10273/8 = 1284 by rfl, show 10273/9 = 1141 by rfl, show 10273/10 = 1027 by rfl]
  rw [thetaCut1_10752, thetaCut0_5136, thetaCut0_3424, thetaCut0_2568, thetaCut0_2054, thetaCut0_1712, thetaCut0_1467, thetaCut0_1284, thetaCut0_1141, thetaCut0_1027]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass10753 : squareBoxPass 10753 11320 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 10753/2 = 5376 by rfl, show 10753/3 = 3584 by rfl, show 10753/4 = 2688 by rfl, show 10753/5 = 2150 by rfl, show 10753/6 = 1792 by rfl, show 10753/7 = 1536 by rfl, show 10753/8 = 1344 by rfl, show 10753/9 = 1194 by rfl, show 10753/10 = 1075 by rfl]
  rw [thetaCut1_11320, thetaCut0_5376, thetaCut0_3584, thetaCut0_2688, thetaCut0_2150, thetaCut0_1792, thetaCut0_1536, thetaCut0_1344, thetaCut0_1194, thetaCut0_1075]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass11321 : squareBoxPass 11321 12006 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 11321/2 = 5660 by rfl, show 11321/3 = 3773 by rfl, show 11321/4 = 2830 by rfl, show 11321/5 = 2264 by rfl, show 11321/6 = 1886 by rfl, show 11321/7 = 1617 by rfl, show 11321/8 = 1415 by rfl, show 11321/9 = 1257 by rfl, show 11321/10 = 1132 by rfl]
  rw [thetaCut1_12006, thetaCut0_5660, thetaCut0_3773, thetaCut0_2830, thetaCut0_2264, thetaCut0_1886, thetaCut0_1617, thetaCut0_1415, thetaCut0_1257, thetaCut0_1132]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass12007 : squareBoxPass 12007 12762 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 12007/2 = 6003 by rfl, show 12007/3 = 4002 by rfl, show 12007/4 = 3001 by rfl, show 12007/5 = 2401 by rfl, show 12007/6 = 2001 by rfl, show 12007/7 = 1715 by rfl, show 12007/8 = 1500 by rfl, show 12007/9 = 1334 by rfl, show 12007/10 = 1200 by rfl]
  rw [thetaCut1_12762, thetaCut0_6003, thetaCut0_4002, thetaCut0_3001, thetaCut0_2401, thetaCut0_2001, thetaCut0_1715, thetaCut0_1500, thetaCut0_1334, thetaCut0_1200]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass12763 : squareBoxPass 12763 13680 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 12763/2 = 6381 by rfl, show 12763/3 = 4254 by rfl, show 12763/4 = 3190 by rfl, show 12763/5 = 2552 by rfl, show 12763/6 = 2127 by rfl, show 12763/7 = 1823 by rfl, show 12763/8 = 1595 by rfl, show 12763/9 = 1418 by rfl, show 12763/10 = 1276 by rfl]
  rw [thetaCut1_13680, thetaCut0_6381, thetaCut0_4254, thetaCut0_3190, thetaCut0_2552, thetaCut0_2127, thetaCut0_1823, thetaCut0_1595, thetaCut0_1418, thetaCut0_1276]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass13681 : squareBoxPass 13681 14746 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 13681/2 = 6840 by rfl, show 13681/3 = 4560 by rfl, show 13681/4 = 3420 by rfl, show 13681/5 = 2736 by rfl, show 13681/6 = 2280 by rfl, show 13681/7 = 1954 by rfl, show 13681/8 = 1710 by rfl, show 13681/9 = 1520 by rfl, show 13681/10 = 1368 by rfl]
  rw [thetaCut1_14746, thetaCut0_6840, thetaCut0_4560, thetaCut0_3420, thetaCut0_2736, thetaCut0_2280, thetaCut0_1954, thetaCut0_1710, thetaCut0_1520, thetaCut0_1368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass14747 : squareBoxPass 14747 15918 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 14747/2 = 7373 by rfl, show 14747/3 = 4915 by rfl, show 14747/4 = 3686 by rfl, show 14747/5 = 2949 by rfl, show 14747/6 = 2457 by rfl, show 14747/7 = 2106 by rfl, show 14747/8 = 1843 by rfl, show 14747/9 = 1638 by rfl, show 14747/10 = 1474 by rfl]
  rw [thetaCut1_15918, thetaCut0_7373, thetaCut0_4915, thetaCut0_3686, thetaCut0_2949, thetaCut0_2457, thetaCut0_2106, thetaCut0_1843, thetaCut0_1638, thetaCut0_1474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass15919 : squareBoxPass 15919 17382 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 15919/2 = 7959 by rfl, show 15919/3 = 5306 by rfl, show 15919/4 = 3979 by rfl, show 15919/5 = 3183 by rfl, show 15919/6 = 2653 by rfl, show 15919/7 = 2274 by rfl, show 15919/8 = 1989 by rfl, show 15919/9 = 1768 by rfl, show 15919/10 = 1591 by rfl]
  rw [thetaCut1_17382, thetaCut0_7959, thetaCut0_5306, thetaCut0_3979, thetaCut0_3183, thetaCut0_2653, thetaCut0_2274, thetaCut0_1989, thetaCut0_1768, thetaCut0_1591]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass17383 : squareBoxPass 17383 19156 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 17383/2 = 8691 by rfl, show 17383/3 = 5794 by rfl, show 17383/4 = 4345 by rfl, show 17383/5 = 3476 by rfl, show 17383/6 = 2897 by rfl, show 17383/7 = 2483 by rfl, show 17383/8 = 2172 by rfl, show 17383/9 = 1931 by rfl, show 17383/10 = 1738 by rfl]
  rw [thetaCut1_19156, thetaCut0_8691, thetaCut0_5794, thetaCut0_4345, thetaCut0_3476, thetaCut0_2897, thetaCut0_2483, thetaCut0_2172, thetaCut0_1931, thetaCut0_1738]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass19157 : squareBoxPass 19157 21268 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 19157/2 = 9578 by rfl, show 19157/3 = 6385 by rfl, show 19157/4 = 4789 by rfl, show 19157/5 = 3831 by rfl, show 19157/6 = 3192 by rfl, show 19157/7 = 2736 by rfl, show 19157/8 = 2394 by rfl, show 19157/9 = 2128 by rfl, show 19157/10 = 1915 by rfl]
  rw [thetaCut1_21268, thetaCut0_9578, thetaCut0_6385, thetaCut0_4789, thetaCut0_3831, thetaCut0_3192, thetaCut0_2736, thetaCut0_2394, thetaCut0_2128, thetaCut0_1915]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass21269 : squareBoxPass 21269 23760 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 21269/2 = 10634 by rfl, show 21269/3 = 7089 by rfl, show 21269/4 = 5317 by rfl, show 21269/5 = 4253 by rfl, show 21269/6 = 3544 by rfl, show 21269/7 = 3038 by rfl, show 21269/8 = 2658 by rfl, show 21269/9 = 2363 by rfl, show 21269/10 = 2126 by rfl]
  rw [thetaCut1_23760, thetaCut0_10634, thetaCut0_7089, thetaCut0_5317, thetaCut0_4253, thetaCut0_3544, thetaCut0_3038, thetaCut0_2658, thetaCut0_2363, thetaCut0_2126]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass23761 : squareBoxPass 23761 26782 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 23761/2 = 11880 by rfl, show 23761/3 = 7920 by rfl, show 23761/4 = 5940 by rfl, show 23761/5 = 4752 by rfl, show 23761/6 = 3960 by rfl, show 23761/7 = 3394 by rfl, show 23761/8 = 2970 by rfl, show 23761/9 = 2640 by rfl, show 23761/10 = 2376 by rfl]
  rw [thetaCut1_26782, thetaCut0_11880, thetaCut0_7920, thetaCut0_5940, thetaCut0_4752, thetaCut0_3960, thetaCut0_3394, thetaCut0_2970, thetaCut0_2640, thetaCut0_2376]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squarePass26783 : squareBoxPass 26783 29999 := by
  unfold squareBoxPass squareBoxUpperRat
  simp only [show 26783/2 = 13391 by rfl, show 26783/3 = 8927 by rfl, show 26783/4 = 6695 by rfl, show 26783/5 = 5356 by rfl, show 26783/6 = 4463 by rfl, show 26783/7 = 3826 by rfl, show 26783/8 = 3347 by rfl, show 26783/9 = 2975 by rfl, show 26783/10 = 2678 by rfl]
  rw [thetaCut1_29999, thetaCut0_13391, thetaCut0_8927, thetaCut0_6695, thetaCut0_5356, thetaCut0_4463, thetaCut0_3826, thetaCut0_3347, thetaCut0_2975, thetaCut0_2678]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squareBoxCertificate (n : ℕ) (hn : 7000 ≤ n) (hhi : n < 30000) :
    weightedFactorial .square n.factorial + 2 * Real.log n + 22 <
      (69/1000:ℝ) * Real.log (n.factorial:ℝ) := by
  by_cases h7042 : n ≤ 7042
  · exact squareBox_gap (lo:=7000) (hi:=7042) (by decide) (by omega) (by omega) squarePass7000
  by_cases h7120 : n ≤ 7120
  · exact squareBox_gap (lo:=7043) (hi:=7120) (by decide) (by omega) (by omega) squarePass7043
  by_cases h7212 : n ≤ 7212
  · exact squareBox_gap (lo:=7121) (hi:=7212) (by decide) (by omega) (by omega) squarePass7121
  by_cases h7320 : n ≤ 7320
  · exact squareBox_gap (lo:=7213) (hi:=7320) (by decide) (by omega) (by omega) squarePass7213
  by_cases h7480 : n ≤ 7480
  · exact squareBox_gap (lo:=7321) (hi:=7480) (by decide) (by omega) (by omega) squarePass7321
  by_cases h7606 : n ≤ 7606
  · exact squareBox_gap (lo:=7481) (hi:=7606) (by decide) (by omega) (by omega) squarePass7481
  by_cases h7740 : n ≤ 7740
  · exact squareBox_gap (lo:=7607) (hi:=7740) (by decide) (by omega) (by omega) squarePass7607
  by_cases h7906 : n ≤ 7906
  · exact squareBox_gap (lo:=7741) (hi:=7906) (by decide) (by omega) (by omega) squarePass7741
  by_cases h8110 : n ≤ 8110
  · exact squareBox_gap (lo:=7907) (hi:=8110) (by decide) (by omega) (by omega) squarePass7907
  by_cases h8328 : n ≤ 8328
  · exact squareBox_gap (lo:=8111) (hi:=8328) (by decide) (by omega) (by omega) squarePass8111
  by_cases h8608 : n ≤ 8608
  · exact squareBox_gap (lo:=8329) (hi:=8608) (by decide) (by omega) (by omega) squarePass8329
  by_cases h8886 : n ≤ 8886
  · exact squareBox_gap (lo:=8609) (hi:=8886) (by decide) (by omega) (by omega) squarePass8609
  by_cases h9198 : n ≤ 9198
  · exact squareBox_gap (lo:=8887) (hi:=9198) (by decide) (by omega) (by omega) squarePass8887
  by_cases h9520 : n ≤ 9520
  · exact squareBox_gap (lo:=9199) (hi:=9520) (by decide) (by omega) (by omega) squarePass9199
  by_cases h9870 : n ≤ 9870
  · exact squareBox_gap (lo:=9521) (hi:=9870) (by decide) (by omega) (by omega) squarePass9521
  by_cases h10272 : n ≤ 10272
  · exact squareBox_gap (lo:=9871) (hi:=10272) (by decide) (by omega) (by omega) squarePass9871
  by_cases h10752 : n ≤ 10752
  · exact squareBox_gap (lo:=10273) (hi:=10752) (by decide) (by omega) (by omega) squarePass10273
  by_cases h11320 : n ≤ 11320
  · exact squareBox_gap (lo:=10753) (hi:=11320) (by decide) (by omega) (by omega) squarePass10753
  by_cases h12006 : n ≤ 12006
  · exact squareBox_gap (lo:=11321) (hi:=12006) (by decide) (by omega) (by omega) squarePass11321
  by_cases h12762 : n ≤ 12762
  · exact squareBox_gap (lo:=12007) (hi:=12762) (by decide) (by omega) (by omega) squarePass12007
  by_cases h13680 : n ≤ 13680
  · exact squareBox_gap (lo:=12763) (hi:=13680) (by decide) (by omega) (by omega) squarePass12763
  by_cases h14746 : n ≤ 14746
  · exact squareBox_gap (lo:=13681) (hi:=14746) (by decide) (by omega) (by omega) squarePass13681
  by_cases h15918 : n ≤ 15918
  · exact squareBox_gap (lo:=14747) (hi:=15918) (by decide) (by omega) (by omega) squarePass14747
  by_cases h17382 : n ≤ 17382
  · exact squareBox_gap (lo:=15919) (hi:=17382) (by decide) (by omega) (by omega) squarePass15919
  by_cases h19156 : n ≤ 19156
  · exact squareBox_gap (lo:=17383) (hi:=19156) (by decide) (by omega) (by omega) squarePass17383
  by_cases h21268 : n ≤ 21268
  · exact squareBox_gap (lo:=19157) (hi:=21268) (by decide) (by omega) (by omega) squarePass19157
  by_cases h23760 : n ≤ 23760
  · exact squareBox_gap (lo:=21269) (hi:=23760) (by decide) (by omega) (by omega) squarePass21269
  by_cases h26782 : n ≤ 26782
  · exact squareBox_gap (lo:=23761) (hi:=26782) (by decide) (by omega) (by omega) squarePass23761
  exact squareBox_gap (lo:=26783) (hi:=29999) (by decide) (by omega) (by omega) squarePass26783

end FactorialSeparation

namespace FactorialSeparation

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma dvd_sub_one_of_pow_sub_one {p k : ℕ} {x : ℤ} (hp : 0 < p) (hk : 0 < k)
    (hc : k.Coprime p.totient) (h : (p : ℤ) ∣ x^k-1) :
    (p : ℤ) ∣ x-1 := by
  letI : NeZero p := ⟨hp.ne'⟩
  let z : ZMod p := x
  have hpow : z^k=1 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at e
    exact sub_eq_zero.1 e
  have hmul : z*z^(k-1)=1 := by
    rw [mul_comm, ← pow_succ,show k-1+1=k by omega,hpow]
  let u : (ZMod p)ˣ := ⟨z,z^(k-1),hmul,by rwa [mul_comm]⟩
  have hu : u^k=1 := by
    apply Units.ext
    simpa [u] using hpow
  have hK := orderOf_dvd_of_pow_eq_one hu
  have hP := orderOf_dvd_card (x := u)
  rw [ZMod.card_units_eq_totient] at hP
  have hU : u = 1 := orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc hK hP)
  have hz : z=1 := congrArg (fun u : (ZMod p)ˣ => (u:ZMod p)) hU
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  push_cast
  change z-1=0
  rw [hz,sub_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma primePower_sub_one {p k e : ℕ} {x : ℤ} (hp : p.Prime) (hk : 0 < k)
    (hc : k.Coprime p) (hcc : k.Coprime (p-1)) (h : ((p^e : ℕ) : ℤ) ∣ x^k-1) :
    ((p^e : ℕ) : ℤ) ∣ x-1 := by
  cases e with
  | zero => simp
  | succ e =>
    apply dvd_sub_one_of_pow_sub_one (pow_pos hp.pos _) hk _ h
    rw [Nat.totient_prime_pow_succ hp]
    exact (hc.pow_right _).mul_right hcc

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma primePower_add_one {p k e : ℕ} {x : ℤ} (hp : p.Prime) (hk : Odd k)
    (hc : k.Coprime p) (hcc : k.Coprime (p-1)) (h : ((p^e : ℕ) : ℤ) ∣ x^k+1) :
    ((p^e : ℕ) : ℤ) ∣ x+1 := by
  have hNeg : ((p^e : ℕ) : ℤ) ∣ (-x)^k-1 := by
    rw [hk.neg_pow,show -x^k-1 = -(x^k+1) by ring,dvd_neg]
    exact h
  have hh := primePower_sub_one hp hk.pos hc hcc hNeg
  rwa [show -x-1 = -(x+1) by ring,dvd_neg] at hh

end FactorialSeparation

namespace FactorialSeparation
open Nat Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def shiftedBase (plus : Bool) (x : ℕ) : ℕ :=
  if plus then x+1 else x-1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def shiftedPower (plus : Bool) (x k : ℕ) : ℕ :=
  if plus then x^k+1 else x^k-1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma scaledPowerSupport {n d x k : ℕ} {plus : Bool} {p : ℕ} (hp : p.Prime)
    (hx : 1 < x) (hk : Odd k) (hd : 0 < d) (hcp : k.Coprime p) (hcd : k.Coprime (p-1))
    (he : n.factorial = d * shiftedPower plus x k) :
    n.factorial.factorization p ≤ (d*shiftedBase plus x).factorization p := by
  let U := shiftedPower plus x k
  let y := shiftedBase plus x
  have hxk : 1 < x^k := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) (by have := hk.pos; omega : 1 ≤ k)
    simpa using hx.trans_le (by simpa using h)
  have hU : 0 < U := by cases plus <;> simp [U,shiftedPower] <;> omega
  have hy : 0 < y := by cases plus <;> simp [y,shiftedBase] <;> omega
  have hpow : p^(U.factorization p) ∣ U := Nat.ordProj_dvd U p
  have hdiv : p^(U.factorization p) ∣ y := by
    cases plus
    · have hz : ((p^(U.factorization p) : ℕ):ℤ) ∣ (x:ℤ)^k - 1 := by
        have h : ((p^(U.factorization p) : ℕ):ℤ) ∣ (U:ℤ) := by exact_mod_cast hpow
        rwa [show (U:ℤ) = (x:ℤ)^k-1 by simp [U,shiftedPower,Nat.cast_sub hxk.le]] at h
      have hy' := primePower_sub_one hp hk.pos hcp hcd hz
      rw [← show (y:ℤ)=(x:ℤ)-1 by simp [y,shiftedBase,Nat.cast_sub hx.le]] at hy'
      exact_mod_cast hy'
    · have hz : ((p^(U.factorization p) : ℕ):ℤ) ∣ (x:ℤ)^k + 1 := by
        have h : ((p^(U.factorization p) : ℕ):ℤ) ∣ (U:ℤ) := by exact_mod_cast hpow
        rwa [show (U:ℤ) = (x:ℤ)^k+1 by simp [U,shiftedPower]] at h
      have hy' := primePower_add_one hp hk hcp hcd hz
      rw [← show (y:ℤ)=(x:ℤ)+1 by simp [y,shiftedBase]] at hy'
      exact_mod_cast hy'
  have hlev := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy)).1 hdiv
  change n.factorial.factorization p ≤ (d*y).factorization p
  rw [he,Nat.factorization_mul (Nat.ne_of_gt hd) (Nat.ne_of_gt hU),
    Nat.factorization_mul (Nat.ne_of_gt hd) (Nat.ne_of_gt hy),Finsupp.add_apply,Finsupp.add_apply]
  exact Nat.add_le_add_left hlev _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def selectedPart (n : ℕ) (primes : Finset ℕ) : ℕ :=
  ∏ p ∈ primes, p^(n.factorial.factorization p)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma selectedPart_dvd_shift {n d x k : ℕ} {plus : Bool} {primes : Finset ℕ}
    (hp : ∀ p ∈ primes, p.Prime) (hx : 1 < x) (hk : Odd k) (hd : 0<d)
    (hc : ∀ p ∈ primes, k.Coprime p ∧ k.Coprime (p-1))
    (he : n.factorial = d * shiftedPower plus x k) :
    selectedPart n primes ∣ d*shiftedBase plus x := by
  have hy : 0 < shiftedBase plus x := by cases plus <;> simp [shiftedBase] <;> omega
  have hpow (p : ℕ) (hpm : p∈primes) : p^(n.factorial.factorization p) ∣ d*shiftedBase plus x :=
    ((hp p hpm).pow_dvd_iff_le_factorization (by positivity)).2
      (scaledPowerSupport (hp p hpm) hx hk hd (hc p hpm).1 (hc p hpm).2 he)
  classical
  let f := n.factorial.factorization.filter fun p => p∈primes
  have hf : f ≤ (d*shiftedBase plus x).factorization := by
    intro p
    by_cases hp' : p∈primes
    · simpa [f,hp'] using
        scaledPowerSupport (hp p hp') hx hk hd (hc p hp').1 (hc p hp').2 he
    · simp [f,hp']
  have heq : f.prod (· ^ ·) = selectedPart n primes := by
    rw [Finsupp.prod_of_support_subset]
    · apply Finset.prod_congr rfl
      intro p hpm
      simp [f,hpm]
    · intro p hpm
      by_contra hp'
      exact (Finsupp.mem_support_iff.1 hpm) (by simp [f,hp'])
    · simp
  rw [← heq]
  exact Nat.prod_pow_dvd_of_le_factorization hf
end FactorialSeparation

namespace FactorialSeparation
open Nat Real Finset
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cubePrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt-1)).all (fun d => n % d != 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma cubePrimeFast_correct (n : ℕ) : cubePrimeFast n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [cubePrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h₂,h⟩
    refine ⟨h₂,?_⟩
    intro m hl hh
    apply h m
    rw [List.mem_range']
    exact ⟨m-2, by omega, by omega⟩
  · rintro ⟨h₂,h⟩
    refine ⟨h₂,?_⟩
    intro m hm
    obtain ⟨k,hk,rfl⟩ := List.mem_range'.1 hm
    exact h _ (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def residueTwo : ℕ ↪ ℕ :=
  ⟨fun i => 3*i+2, by intro a b h; change 3*a+2=3*b+2 at h; omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cubeChunk (lo hi : ℕ) : Finset ℕ :=
  ((Ico lo hi).map residueTwo).filter fun p => cubePrimeFast p

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cubePrimes (P : ℕ) : Finset ℕ :=
  cubeChunk 0 ((P+1)/3)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cubeExps (L p : ℕ) : Finset ℕ :=
  Ico 1 (min 24 (Nat.log p (L/4)+1))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def logBits (p : ℕ) : ℕ := approxBitsLo p / 4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tableA (L : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, ∑ e ∈ cubeExps L p, logBits p * 1000000 / p^e

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tableT (L : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, ∑ _ ∈ cubeExps L p, logBits p

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma logBits_bound {p : ℕ} (hp : p.Prime) :
    (693/32000:ℝ)*logBits p ≤ Real.log p := by
  have ha : (2:ℝ)^approxBitsLo p ≤ (p:ℝ)^128 := by
    exact_mod_cast (approxBits_bounds hp.pos).1
  have hl := log_le_log (by positivity : (0:ℝ) < 2^approxBitsLo p) ha
  rw [Real.log_pow,Real.log_pow] at hl
  have hb : ((logBits p:ℕ):ℝ)*4 ≤ approxBitsLo p := by
    exact_mod_cast Nat.div_mul_le_self (approxBitsLo p) 4
  have h2 : (693/1000:ℝ) ≤ Real.log 2 := le_trans (by norm_num) log_two_gt_d9.le
  have hb1 := mul_le_mul_of_nonneg_right hb (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hb2 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ logBits p by positivity)
  have hl' : (approxBitsLo p : ℝ) * Real.log 2 ≤ 128 * Real.log p := hl
  linarith only [hl',hb1,hb2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma scaledFloor_bound {n b q : ℕ} (hq : 0 < q) :
    (n:ℝ) * ((b*1000000/q:ℕ):ℝ) / 1000000 - b ≤ (b:ℝ) * ((n/q:ℕ):ℝ) := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : ((b*1000000/q:ℕ):ℝ) * q ≤ (b:ℝ)*1000000 := by
    exact_mod_cast Nat.div_mul_le_self (b*1000000) q
  have hq2 : (n:ℝ) ≤ ((n/q:ℕ):ℝ)*q+q := by
    exact_mod_cast (Nat.lt_div_mul_add hq : n < n/q*q+q).le
  have hb : 0 ≤ ((b*1000000/q:ℕ):ℝ) := by positivity
  have hb' : 0 ≤ (b:ℝ) := by positivity
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hq1 hn
  have hx := mul_le_mul_of_nonneg_left hq2 hb'
  have hz := calc
    (n:ℝ)*((b*1000000/q:ℕ):ℝ)*q ≤ n*((b:ℝ)*1000000) := by nlinarith [hm]
    _ ≤ b*(((n/q:ℕ):ℝ)*q+q)*1000000 := by nlinarith [hx]
  apply le_of_mul_le_mul_right _ hqR
  nlinarith [hz]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma selectedPart_bound (L n : ℕ) (S : Finset ℕ)
    (primeOf : ∀ p ∈ S, p.Prime) (hn : n < 4000000) :
    (693/32000:ℝ) * ((n:ℝ)*(tableA L S:ℝ)/1000000 - (tableT L S:ℝ)) ≤
      log (selectedPart n S : ℝ) := by
  classical
  have hExp (p : ℕ) (hp : p.Prime) :
      ∑ e ∈ cubeExps L p, n / p^e ≤ n.factorial.factorization p := by
    have hpow : n < p^24 := by
      have hMore := Nat.pow_le_pow_left hp.two_le 24
      exact hn.trans_le ((by decide : 4000000 ≤ 2^24).trans hMore)
    by_cases hn0 : n = 0
    · simp [hn0]
    have hh : Nat.log p n < 24 := Nat.log_lt_of_lt_pow hn0 hpow
    rw [Nat.factorization_factorial hp hh]
    apply sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro i hi
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Ico.2 ⟨hlo,hhi.trans_le (min_le_left _ _)⟩
  have step (p : ℕ) (h : p∈S) :
      (693/32000:ℝ) * (∑ e ∈ cubeExps L p,
        ((n:ℝ) * ((logBits p*1000000/p^e:ℕ):ℝ) / 1000000 - (logBits p:ℝ))) ≤
      (n.factorial.factorization p : ℝ) * Real.log p := by
    have hp := primeOf p h
    have hbound : ∑ e ∈ cubeExps L p,
        ((n:ℝ) * ((logBits p*1000000/p^e:ℕ):ℝ) /1000000 - (logBits p:ℝ)) ≤
        ∑ e ∈ cubeExps L p, (logBits p:ℝ)*((n/p^e:ℕ):ℝ) :=
      sum_le_sum fun e _ => scaledFloor_bound (pow_pos hp.pos _)
    have hx : ∑ e ∈ cubeExps L p, ((n / p^e : ℕ) : ℝ) ≤ n.factorial.factorization p := by
      exact_mod_cast hExp p hp
    have hc : (0:ℝ) ≤ (693/32000:ℝ) * logBits p := by positivity
    refine (mul_le_mul_of_nonneg_left hbound (show (0:ℝ) ≤ 693/32000 by norm_num)).trans ?_
    rw [← Finset.mul_sum]
    calc
      _ = (∑ e ∈ cubeExps L p, ((n/p^e:ℕ):ℝ))*((693/32000:ℝ)*logBits p) := by ring
      _ ≤ _ := mul_le_mul hx (logBits_bound hp) hc (by positivity)
  have hs := sum_le_sum step
  unfold selectedPart
  rw [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast pow_ne_zero _ (primeOf p h).ne_zero)]
  simp only [Nat.cast_pow,Real.log_pow] 
  rw [← Finset.mul_sum] at hs
  convert hs using 1
  unfold tableA tableT
  push_cast
  simp only [Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
end
end FactorialSeparation

namespace FactorialSeparation
open Real Finset
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma shiftedProduct_log_upper {n d x k : ℕ} {plus : Bool} (hn : 1 ≤ n) (hd : 0 < d)
    (hdn : d ≤ n) (hx : 1 < x) (hk : 0 < k)
    (he : n.factorial = d * shiftedPower plus x k) :
    log ((d*shiftedBase plus x:ℕ):ℝ) ≤
      log n + log 2 + (log (n.factorial:ℝ)+log 2)/(k:ℝ) := by
  let y := shiftedBase plus x
  have hy : 0 < y := by cases plus <;> simp [y,shiftedBase] <;> omega
  have hxy : y ≤ 2*x := by cases plus <;> simp [y,shiftedBase] <;> omega
  have hU : shiftedPower plus x k ≤ n.factorial := by
    rw [he]
    simpa only [one_mul] using Nat.mul_le_mul_right (shiftedPower plus x k) (show 1 ≤ d by omega)
  have hK : x^k ≤ 2*n.factorial := by
    have hh := n.factorial_pos
    cases plus <;> simp [shiftedPower] at hU <;> omega
  have hlogx : log x ≤ (log (n.factorial:ℝ)+log 2)/(k:ℝ) := by
    have hXR : (x:ℝ)^k ≤ (2:ℝ)*(n.factorial:ℝ) := by exact_mod_cast hK
    have h := log_le_log (by positivity : (0:ℝ)<(x:ℝ)^k) hXR
    rw [log_pow,log_mul (by norm_num) (by positivity)] at h
    apply (le_div_iff₀ (by positivity : (0:ℝ)<k)).2
    linarith only [h]
  have hdL : log d ≤ log n := log_le_log (by positivity) (by exact_mod_cast hdn)
  have hyL : log y ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by exact_mod_cast hy)
    exact_mod_cast hxy
  rw [show shiftedBase plus x = y by rfl,Nat.cast_mul,log_mul (by positivity) (by exact_mod_cast hy.ne')]
  linarith

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma scaledLog_interval {n d x k L U B K : ℕ} {plus : Bool}
    (hL : 1 ≤ L) (hlo : L ≤ n) (hhi : n < U) (h2 : U ≤ 2^B)
    (hd : 0 < d) (hdn : d ≤ n) (hx : 1 < x) (hk : 0<K) (hK : K≤k)
    (he : n.factorial = d * shiftedPower plus x k) :
    log ((d*shiftedBase plus x:ℕ):ℝ) ≤
      (n:ℝ)*(((694/1000:ℝ)*B-1)/K) +
        ((694/1000:ℝ)*(B+2)*(1+1/K)+2) := by
  have hn : 1 ≤ n := hL.trans hlo
  have hk0 : 0<k := hk.trans_le hK
  have hh := shiftedProduct_log_upper hn hd hdn hx hk0 he
  have hl := (logFactorial_sandwich n (by omega)).2
  have hd' := (log_sandwich (y:=(n:ℝ)) (x:=(n:ℝ)+1) (by positivity) (by linarith)).2
  rw [show (n:ℝ)+1-n=1 by ring,one_mul] at hd'
  have hLx : log ((n:ℝ)+1) ≤ (694/1000:ℝ)*B := by
    have hr : (n:ℝ)+1 ≤ (2:ℝ)^B := by exact_mod_cast (show n+1 ≤ 2^B by omega)
    have hlog := log_le_log (by positivity : (0:ℝ)<(n:ℝ)+1) hr
    rw [log_pow] at hlog
    nlinarith only [hlog,mul_nonneg (show (0:ℝ)≤B by positivity)
      (show 0 ≤ 694/1000-log 2 by linarith [log_two_lt_d9])]
  have hLn : log (n:ℝ) ≤ (694/1000:ℝ)*B :=
    (log_le_log (by positivity : (0:ℝ)<n) (by linarith : (n:ℝ)≤(n:ℝ)+1)).trans hLx
  have hcoef : (n:ℝ)*log n ≤ (n:ℝ)*((694/1000:ℝ)*B) :=
    mul_le_mul_of_nonneg_left hLn (by positivity)
  have hlarge : log (n.factorial:ℝ) ≤ (n:ℝ)*((694/1000:ℝ)*B-1)+(694/1000:ℝ)*B+1 := by
    unfold balanceFn at hd' hl
    linarith [hl,hd',hcoef,hLx]
  have hc : (K:ℝ)≤k := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) := by positivity
  have hpos : 0 ≤ log (n.factorial:ℝ)+log 2 := add_nonneg
    (log_nonneg (by exact_mod_cast n.factorial_pos)) (log_nonneg (by norm_num))
  have hsmall := div_le_div_of_nonneg_left hpos hp hc
  have hbig := div_le_div_of_nonneg_right
    (add_le_add hlarge (show log 2≤(694/1000:ℝ) by linarith [log_two_lt_d9])) hp.le
  have hbig' := div_le_div_of_nonneg_right (show (1:ℝ)≤K by exact_mod_cast hk) hp.le
  have hk1 : (1:ℝ)/K≤1 := (div_le_iff₀ hp).2 (by simpa only [one_mul] using (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega)))
  have hcur : ((n:ℝ)*((694/1000:ℝ)*B-1)+(694/1000:ℝ)*B+1+(694/1000:ℝ))/K =
    (n:ℝ)*(((694/1000:ℝ)*B-1)/K)+(694/1000:ℝ)*B/K+1/K+(694/1000:ℝ)/K := by ring
  rw [hcur] at hbig
  have hm : log ((d*shiftedBase plus x:ℕ):ℝ) ≤
      (694/1000:ℝ)*B + 694/1000 + ((n:ℝ)*(((694/1000:ℝ)*B-1)/K) +
        (694/1000:ℝ)*B/K + 1/K + (694/1000:ℝ)/K) :=
    hh.trans (add_le_add (add_le_add hLn (by linarith [log_two_lt_d9])) (hsmall.trans hbig))
  apply hm.trans
  have hD : (694/1000:ℝ)*(B+2)*(1+1/K)+2 =
      (694/1000:ℝ)*B+(694/1000:ℝ)*B/K + (1388/1000:ℝ) + (1388/1000:ℝ)/K + 2 := by
    ring
  rw [hD]
  simp only [div_eq_mul_inv, one_mul] at hk1 ⊢
  ring_nf
  linarith only [hk1]

end
end FactorialSeparation
namespace FactorialSeparation
open Real Finset
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tablePass (L B K : ℕ) (S : Finset ℕ) : Prop :=
  (((694/1000:ℚ)*B-1)/K)*L + ((694/1000:ℚ)*(B+2)*(1+(1:ℚ)/K)+2) <
    (693/32000:ℚ)*((L:ℚ)*(tableA L S:ℚ)/1000000 - (tableT L S:ℚ))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma scaledSelectedTable {L B K n d x k : ℕ} {S : Finset ℕ} {plus : Bool}
    (hL : 1 ≤ L) (hlo : L ≤ n) (hhi : n < 4000000) (h2 : n < 2^B)
    (hc : tablePass L B K S) (hd : 0 < d) (hdn : d ≤ n) (hx : 1 < x)
    (hK0 : 0 < K) (hK : K ≤ k) (hkOdd : Odd k)
    (hp : ∀ p ∈ S, p.Prime)
    (hcop : ∀ p ∈ S, k.Coprime p ∧ k.Coprime (p-1))
    (he : n.factorial = d * shiftedPower plus x k) : False := by
  have hdv := selectedPart_dvd_shift hp hx hkOdd hd hcop he
  have hpos : 0 < selectedPart n S := by
    unfold selectedPart
    exact prod_pos (fun p h => pow_pos (hp p h).pos _)
  have hposR : (0:ℝ) < selectedPart n S := by exact_mod_cast hpos
  have hprod : 0 < d*shiftedBase plus x := by
    apply Nat.mul_pos hd
    cases plus <;> simp [shiftedBase] <;> omega
  have hDvd : (selectedPart n S : ℝ) ≤ ((d*shiftedBase plus x:ℕ):ℝ) := by
    exact_mod_cast Nat.le_of_dvd hprod hdv
  have hM := log_le_log hposR hDvd
  have hl := selectedPart_bound L n S hp hhi
  have hu := scaledLog_interval (L:=L) (U:=2^B) (B:=B) (K:=K) hL hlo h2 (le_refl _)
    hd hdn hx hK0 hK he
  let H : ℝ := 693/32000
  let A : ℝ := (tableA L S:ℝ)/1000000
  let T : ℝ := tableT L S
  let C : ℝ := ((694/1000:ℝ)*B-1)/K
  let D : ℝ := (694/1000:ℝ)*(B+2)*(1+(1:ℝ)/K)+2
  have ht : C*(L:ℝ)+D < H*((L:ℝ)*A-T) := by
    unfold tablePass at hc
    dsimp [H,A,T,C,D]
    have hc' := (Rat.cast_lt (K := ℝ)).2 hc
    push_cast at hc'
    convert hc' using 1 <;> ring
  have hlR : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hratio : 1 ≤ (n:ℝ)/L := (le_div_iff₀ hlR).2 (by
    rw [one_mul]
    exact_mod_cast hlo)
  have Tpos : 0 ≤ H*T := by dsimp [H,T]; positivity
  have Dpos : 0 ≤ D := by dsimp [D]; positivity
  have ht' := mul_lt_mul_of_pos_right ht (show (0:ℝ) < (n:ℝ)/L from zero_lt_one.trans_le hratio)
  have hD := mul_le_mul_of_nonneg_left hratio Dpos
  have hT := mul_le_mul_of_nonneg_left hratio Tpos
  rw [mul_one] at hD hT
  have hh' : (C*(L:ℝ)+D)*((n:ℝ)/L) = C*n + D*((n:ℝ)/L) := by
    field_simp [hlR.ne'] <;> ring
  have hh'' : H*((L:ℝ)*A-T)*((n:ℝ)/L) = H*((n:ℝ)*A)-H*T*((n:ℝ)/L) := by
    field_simp [hlR.ne'] <;> ring
  rw [hh',hh''] at ht'
  have heq : (n:ℝ)*A=(n:ℝ)*(tableA L S:ℝ)/1000000 := by dsimp [A]; ring
  have Hlb : H*((n:ℝ)*A-T) ≤ log (selectedPart n S:ℝ) := by
    rw [heq]
    exact hl
  change _ ≤ (n:ℝ)*C+D at hu
  rw [mul_sub] at Hlb
  rw [mul_comm (n:ℝ) C] at hu
  have hleft := add_le_add_right hD (C*(n:ℝ))
  have hright := sub_le_sub_left hT (H*((n:ℝ)*A))
  exact (not_lt_of_ge (hright.trans (Hlb.trans (hM.trans (hu.trans hleft))))) ht'


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma scaledCubeTable {L P B n d x : ℕ} {plus : Bool}
    (hL : 1 ≤ L) (hlo : L ≤ n) (hhi : n < 4000000) (h2 : n < 2^B)
    (hc : tablePass L B 3 (cubePrimes P)) (hd : 0 < d) (hdn : d ≤ n) (hx : 1 < x)
    (he : n.factorial = d * shiftedPower plus x 3) : False := by
  have hp (p : ℕ) (h : p ∈ cubePrimes P) : p.Prime := (cubePrimeFast_correct p).1 (Finset.mem_filter.1 h).2
  have hcop (p : ℕ) (h : p ∈ cubePrimes P) : Nat.Coprime 3 p ∧ Nat.Coprime 3 (p-1) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (Finset.mem_filter.1 h).1
    change Nat.Coprime 3 (3*i+2) ∧ Nat.Coprime 3 (3*i+2-1)
    constructor <;> apply Nat.prime_three.coprime_iff_not_dvd.2 <;>
      intro hD <;> have := Nat.mod_eq_zero_of_dvd hD <;> omega
  exact scaledSelectedTable hL hlo hhi h2 hc hd hdn hx (by decide) (le_refl 3)
    (by decide) hp hcop he

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def fivePrimes : Finset ℕ := {2,3,7,13,17,19,23,29,37,43}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def largePrimes : Finset ℕ := {2,3,5}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma fivePrimes_spec {p : ℕ} (hp : p ∈ fivePrimes) :
    p.Prime ∧ Nat.Coprime 5 p ∧ Nat.Coprime 5 (p-1) := by
  simp only [fivePrimes,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma largePrimes_spec {p k : ℕ} (hp : p ∈ largePrimes) (hk : 7 ≤ k)
    (hkP : k.Prime) : p.Prime ∧ k.Coprime p ∧ k.Coprime (p-1) := by
  have H : p.Prime ∧ p ≤ 5 := by
    simp only [largePrimes,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  have hn : 0 < p - 1 := by have := H.1.two_le; omega
  exact ⟨H.1, hkP.coprime_iff_not_dvd.2 (fun h => by
    have := Nat.le_of_dvd H.1.pos h
    omega), hkP.coprime_iff_not_dvd.2 (fun h => by
    have := Nat.le_of_dvd hn h
    omega)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fiveScaledFinite {n d x k : ℕ} {plus : Bool}
    (hlo : 32 ≤ n) (hhi : n < 10000) (hd : 0 < d) (hdn : d ≤ n) (hx : 1 < x)
    (hk : k = 5) (hkP : k.Prime)
    (he : n.factorial = d * shiftedPower plus x k) : False := by
  subst k
  have hp (q : ℕ) (hq : q ∈ fivePrimes) := (fivePrimes_spec hq).1
  have hc (q : ℕ) (hq : q ∈ fivePrimes) := (fivePrimes_spec hq).2
  have hOdd : Odd (5:ℕ) := by decide
  have hK : 5 ≤ (5:ℕ) := le_rfl
  by_cases hh6 : n < 64
  · exact scaledSelectedTable (L:=32) (B:=6) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh7 : n < 128
  · exact scaledSelectedTable (L:=64) (B:=7) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh8 : n < 256
  · exact scaledSelectedTable (L:=128) (B:=8) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh9 : n < 512
  · exact scaledSelectedTable (L:=256) (B:=9) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh10 : n < 1024
  · exact scaledSelectedTable (L:=512) (B:=10) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh11 : n < 2048
  · exact scaledSelectedTable (L:=1024) (B:=11) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh12 : n < 4096
  · exact scaledSelectedTable (L:=2048) (B:=12) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh13 : n < 8192
  · exact scaledSelectedTable (L:=4096) (B:=13) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  exact scaledSelectedTable (L:=8192) (B:=14) (K:=5) (S:=fivePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma higherScaledFinite {n d x k : ℕ} {plus : Bool}
    (hlo : 32 ≤ n) (hhi : n < 10000) (hd : 0 < d) (hdn : d ≤ n) (hx : 1 < x)
    (hk : 7 ≤ k) (hkP : k.Prime)
    (he : n.factorial = d * shiftedPower plus x k) : False := by
  have hp (q : ℕ) (hq : q ∈ largePrimes) := (largePrimes_spec hq hk hkP).1
  have hc (q : ℕ) (hq : q ∈ largePrimes) := (largePrimes_spec hq hk hkP).2
  have hOdd := hkP.odd_of_ne_two (by omega)
  have hK := hk
  by_cases hh6 : n < 64
  · exact scaledSelectedTable (L:=32) (B:=6) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh7 : n < 128
  · exact scaledSelectedTable (L:=64) (B:=7) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh8 : n < 256
  · exact scaledSelectedTable (L:=128) (B:=8) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh9 : n < 512
  · exact scaledSelectedTable (L:=256) (B:=9) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh10 : n < 1024
  · exact scaledSelectedTable (L:=512) (B:=10) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh11 : n < 2048
  · exact scaledSelectedTable (L:=1024) (B:=11) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh12 : n < 4096
  · exact scaledSelectedTable (L:=2048) (B:=12) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  by_cases hh13 : n < 8192
  · exact scaledSelectedTable (L:=4096) (B:=13) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he
  exact scaledSelectedTable (L:=8192) (B:=14) (K:=7) (S:=largePrimes)
      (by decide) (by omega) (by omega) (by omega)
      (by unfold tablePass; decide +kernel) hd hdn hx (by decide) hK hOdd hp hc he


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cubeChunk_join {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    cubeChunk i j ∪ cubeChunk j k = cubeChunk i k := by
  ext p
  simp only [cubeChunk,Finset.mem_union,Finset.mem_filter,Finset.mem_map,Finset.mem_Ico]
  constructor
  · rintro (⟨⟨a, ha, rfl⟩,hp⟩|⟨⟨a, ha, rfl⟩,hp⟩)
    · exact ⟨⟨a,⟨ha.1,ha.2.trans_le hjk⟩,rfl⟩,hp⟩
    · exact ⟨⟨a,⟨hij.trans ha.1,ha.2⟩,rfl⟩,hp⟩
  · rintro ⟨⟨a,ha,rfl⟩,hp⟩
    by_cases e : a < j
    · exact Or.inl ⟨⟨a,⟨ha.1,e⟩,rfl⟩,hp⟩
    · exact Or.inr ⟨⟨a,⟨by omega,ha.2⟩,rfl⟩,hp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cubeChunk_disjoint (i j k : ℕ) :
    Disjoint (cubeChunk i j) (cubeChunk j k) := by
  apply Finset.disjoint_left.2
  intro p hp hq
  obtain ⟨a,ha,e⟩ := Finset.mem_map.1 (Finset.mem_filter.1 hp).1
  obtain ⟨b,hb,f⟩ := Finset.mem_map.1 (Finset.mem_filter.1 hq).1
  have hab : a=b := residueTwo.injective (e.trans f.symm)
  have h1 := (Finset.mem_Ico.1 ha).2
  have h2 := (Finset.mem_Ico.1 hb).1
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cubeChunk_tableJoin {L i j k A1 A2 T1 T2 : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k)
    (hl : tableA L (cubeChunk i j) = A1 ∧ tableT L (cubeChunk i j) = T1)
    (hr : tableA L (cubeChunk j k) = A2 ∧ tableT L (cubeChunk j k) = T2) :
    tableA L (cubeChunk i k) = A1+A2 ∧ tableT L (cubeChunk i k) = T1+T2 := by
  rw [← cubeChunk_join hij hjk]
  constructor
  · unfold tableA at hl hr ⊢
    rw [Finset.sum_union (cubeChunk_disjoint i j k),hl.1,hr.1]
  · unfold tableT at hl hr ⊢
    rw [Finset.sum_union (cubeChunk_disjoint i j k),hl.2,hr.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount400_0 :
    tableA 400 (cubeChunk 0 28) = 98307106 ∧ tableT 400 (cubeChunk 0 28) = 1998 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal400 :
    tableA 400 (cubePrimes 83) = 98307106 ∧ tableT 400 (cubePrimes 83) = 1998 :=
  cubeCount400_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck400 : tablePass 400 10 3 (cubePrimes 83) := by
  unfold tablePass
  rw [cubeCountTotal400.1,cubeCountTotal400.2]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCount800_0 :
    tableA 800 (cubeChunk 0 36) = 106502293 ∧ tableT 800 (cubeChunk 0 36) = 2849 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeCountTotal800 :
    tableA 800 (cubePrimes 107) = 106502293 ∧ tableT 800 (cubePrimes 107) = 2849 :=
  cubeCount800_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubeScaledCheck800 : tablePass 800 11 3 (cubePrimes 107) := by
  unfold tablePass
  rw [cubeCountTotal800.1,cubeCountTotal800.2]
  decide +kernel
end
end FactorialSeparation
