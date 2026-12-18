import Conjectures.ArxivProblems.FactorialSeparation.Part08

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_640 : thetaFold 1 640 128 = 24200 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_768 : thetaBlock 1 0 768 = 135423 :=
  thetaBlock_increment prefix1_640 ((thetaFold_eq 1 640 128).symm.trans thetaStep1_640) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_768 : thetaFold 1 768 128 = 23612 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_896 : thetaBlock 1 0 896 = 159035 :=
  thetaBlock_increment prefix1_768 ((thetaFold_eq 1 768 128).symm.trans thetaStep1_768) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_896 : thetaFold 1 896 128 = 22860 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1024 : thetaBlock 1 0 1024 = 181895 :=
  thetaBlock_increment prefix1_896 ((thetaFold_eq 1 896 128).symm.trans thetaStep1_896) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1024 : thetaFold 1 1024 128 = 23244 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1152 : thetaBlock 1 0 1152 = 205139 :=
  thetaBlock_increment prefix1_1024 ((thetaFold_eq 1 1024 128).symm.trans thetaStep1_1024) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1152 : thetaFold 1 1152 128 = 22317 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1280 : thetaBlock 1 0 1280 = 227456 :=
  thetaBlock_increment prefix1_1152 ((thetaFold_eq 1 1152 128).symm.trans thetaStep1_1152) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1280 : thetaFold 1 1280 128 = 19934 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1408 : thetaBlock 1 0 1408 = 247390 :=
  thetaBlock_increment prefix1_1280 ((thetaFold_eq 1 1280 128).symm.trans thetaStep1_1280) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1408 : thetaFold 1 1408 128 = 26944 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1536 : thetaBlock 1 0 1536 = 274334 :=
  thetaBlock_increment prefix1_1408 ((thetaFold_eq 1 1408 128).symm.trans thetaStep1_1408) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1536 : thetaFold 1 1536 128 = 25897 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1664 : thetaBlock 1 0 1664 = 300231 :=
  thetaBlock_increment prefix1_1536 ((thetaFold_eq 1 1536 128).symm.trans thetaStep1_1536) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1664 : thetaFold 1 1664 128 = 23428 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1792 : thetaBlock 1 0 1792 = 323659 :=
  thetaBlock_increment prefix1_1664 ((thetaFold_eq 1 1664 128).symm.trans thetaStep1_1664) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1792 : thetaFold 1 1792 128 = 20872 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_1920 : thetaBlock 1 0 1920 = 344531 :=
  thetaBlock_increment prefix1_1792 ((thetaFold_eq 1 1792 128).symm.trans thetaStep1_1792) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_1920 : thetaFold 1 1920 128 = 22455 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2048 : thetaBlock 1 0 2048 = 366986 :=
  thetaBlock_increment prefix1_1920 ((thetaFold_eq 1 1920 128).symm.trans thetaStep1_1920) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2048 : thetaFold 1 2048 128 = 24050 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2176 : thetaBlock 1 0 2176 = 391036 :=
  thetaBlock_increment prefix1_2048 ((thetaFold_eq 1 2048 128).symm.trans thetaStep1_2048) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2176 : thetaFold 1 2176 128 = 22818 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2304 : thetaBlock 1 0 2304 = 413854 :=
  thetaBlock_increment prefix1_2176 ((thetaFold_eq 1 2176 128).symm.trans thetaStep1_2176) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2304 : thetaFold 1 2304 128 = 25849 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2432 : thetaBlock 1 0 2432 = 439703 :=
  thetaBlock_increment prefix1_2304 ((thetaFold_eq 1 2304 128).symm.trans thetaStep1_2304) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2432 : thetaFold 1 2432 111 = 15889 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2543 : thetaBlock 1 0 2543 = 455592 :=
  thetaBlock_increment prefix1_2432 ((thetaFold_eq 1 2432 111).symm.trans thetaStep1_2432) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2542 : (∑ i ∈ Nat.primesLE 2542, approxBitsHi i) = 455592 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2542).trans prefix1_2543
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2543 : thetaFold 1 2543 48 = 7251 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2591 : thetaBlock 1 0 2591 = 462843 :=
  thetaBlock_increment prefix1_2543 ((thetaFold_eq 1 2543 48).symm.trans thetaStep1_2543) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2590 : (∑ i ∈ Nat.primesLE 2590, approxBitsHi i) = 462843 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2590).trans prefix1_2591
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2591 : thetaFold 1 2591 68 = 11637 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2659 : thetaBlock 1 0 2659 = 474480 :=
  thetaBlock_increment prefix1_2591 ((thetaFold_eq 1 2591 68).symm.trans thetaStep1_2591) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2658 : (∑ i ∈ Nat.primesLE 2658, approxBitsHi i) = 474480 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2658).trans prefix1_2659
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2659 : thetaFold 1 2659 52 = 14592 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2711 : thetaBlock 1 0 2711 = 489072 :=
  thetaBlock_increment prefix1_2659 ((thetaFold_eq 1 2659 52).symm.trans thetaStep1_2659) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2710 : (∑ i ∈ Nat.primesLE 2710, approxBitsHi i) = 489072 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2710).trans prefix1_2711
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2711 : thetaFold 1 2711 42 = 10233 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2753 : thetaBlock 1 0 2753 = 499305 :=
  thetaBlock_increment prefix1_2711 ((thetaFold_eq 1 2711 42).symm.trans thetaStep1_2711) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2752 : (∑ i ∈ Nat.primesLE 2752, approxBitsHi i) = 499305 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2752).trans prefix1_2753
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2753 : thetaFold 1 2753 48 = 8791 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2801 : thetaBlock 1 0 2801 = 508096 :=
  thetaBlock_increment prefix1_2753 ((thetaFold_eq 1 2753 48).symm.trans thetaStep1_2753) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2800 : (∑ i ∈ Nat.primesLE 2800, approxBitsHi i) = 508096 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2800).trans prefix1_2801
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2801 : thetaFold 1 2801 50 = 8809 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2851 : thetaBlock 1 0 2851 = 516905 :=
  thetaBlock_increment prefix1_2801 ((thetaFold_eq 1 2801 50).symm.trans thetaStep1_2801) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2850 : (∑ i ∈ Nat.primesLE 2850, approxBitsHi i) = 516905 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2850).trans prefix1_2851
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2851 : thetaFold 1 2851 58 = 10299 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2909 : thetaBlock 1 0 2909 = 527204 :=
  thetaBlock_increment prefix1_2851 ((thetaFold_eq 1 2851 58).symm.trans thetaStep1_2851) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2908 : (∑ i ∈ Nat.primesLE 2908, approxBitsHi i) = 527204 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2908).trans prefix1_2909
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2909 : thetaFold 1 2909 90 = 13287 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_2999 : thetaBlock 1 0 2999 = 540491 :=
  thetaBlock_increment prefix1_2909 ((thetaFold_eq 1 2909 90).symm.trans thetaStep1_2909) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_2998 : (∑ i ∈ Nat.primesLE 2998, approxBitsHi i) = 540491 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 2998).trans prefix1_2999
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_2999 : thetaFold 1 2999 110 = 19262 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3109 : thetaBlock 1 0 3109 = 559753 :=
  thetaBlock_increment prefix1_2999 ((thetaFold_eq 1 2999 110).symm.trans thetaStep1_2999) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_3108 : (∑ i ∈ Nat.primesLE 3108, approxBitsHi i) = 559753 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 3108).trans prefix1_3109
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3109 : thetaFold 1 3109 128 = 22350 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3237 : thetaBlock 1 0 3237 = 582103 :=
  thetaBlock_increment prefix1_3109 ((thetaFold_eq 1 3109 128).symm.trans thetaStep1_3109) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3237 : thetaFold 1 3237 16 = 1495 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3253 : thetaBlock 1 0 3253 = 583598 :=
  thetaBlock_increment prefix1_3237 ((thetaFold_eq 1 3237 16).symm.trans thetaStep1_3237) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_3252 : (∑ i ∈ Nat.primesLE 3252, approxBitsHi i) = 583598 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 3252).trans prefix1_3253
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3253 : thetaFold 1 3253 128 = 26965 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3381 : thetaBlock 1 0 3381 = 610563 :=
  thetaBlock_increment prefix1_3253 ((thetaFold_eq 1 3253 128).symm.trans thetaStep1_3253) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3381 : thetaFold 1 3381 32 = 4507 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3413 : thetaBlock 1 0 3413 = 615070 :=
  thetaBlock_increment prefix1_3381 ((thetaFold_eq 1 3381 32).symm.trans thetaStep1_3381) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_3412 : (∑ i ∈ Nat.primesLE 3412, approxBitsHi i) = 615070 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 3412).trans prefix1_3413
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3413 : thetaFold 1 3413 128 = 24113 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3541 : thetaBlock 1 0 3541 = 639183 :=
  thetaBlock_increment prefix1_3413 ((thetaFold_eq 1 3413 128).symm.trans thetaStep1_3413) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3541 : thetaFold 1 3541 42 = 9066 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3583 : thetaBlock 1 0 3583 = 648249 :=
  thetaBlock_increment prefix1_3541 ((thetaFold_eq 1 3541 42).symm.trans thetaStep1_3541) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_3582 : (∑ i ∈ Nat.primesLE 3582, approxBitsHi i) = 648249 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 3582).trans prefix1_3583
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3583 : thetaFold 1 3583 128 = 25762 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3711 : thetaBlock 1 0 3711 = 674011 :=
  thetaBlock_increment prefix1_3583 ((thetaFold_eq 1 3583 128).symm.trans thetaStep1_3583) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3711 : thetaFold 1 3711 68 = 10641 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3779 : thetaBlock 1 0 3779 = 684652 :=
  thetaBlock_increment prefix1_3711 ((thetaFold_eq 1 3711 68).symm.trans thetaStep1_3711) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_3778 : (∑ i ∈ Nat.primesLE 3778, approxBitsHi i) = 684652 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 3778).trans prefix1_3779
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3779 : thetaFold 1 3779 128 = 21347 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_3907 : thetaBlock 1 0 3907 = 705999 :=
  thetaBlock_increment prefix1_3779 ((thetaFold_eq 1 3779 128).symm.trans thetaStep1_3779) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_3907 : thetaFold 1 3907 106 = 21421 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4013 : thetaBlock 1 0 4013 = 727420 :=
  thetaBlock_increment prefix1_3907 ((thetaFold_eq 1 3907 106).symm.trans thetaStep1_3907) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_4012 : (∑ i ∈ Nat.primesLE 4012, approxBitsHi i) = 727420 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 4012).trans prefix1_4013
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4013 : thetaFold 1 4013 128 = 26117 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4141 : thetaBlock 1 0 4141 = 753537 :=
  thetaBlock_increment prefix1_4013 ((thetaFold_eq 1 4013 128).symm.trans thetaStep1_4013) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4141 : thetaFold 1 4141 128 = 23136 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4269 : thetaBlock 1 0 4269 = 776673 :=
  thetaBlock_increment prefix1_4141 ((thetaFold_eq 1 4141 128).symm.trans thetaStep1_4141) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4269 : thetaFold 1 4269 4 = 1545 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4273 : thetaBlock 1 0 4273 = 778218 :=
  thetaBlock_increment prefix1_4269 ((thetaFold_eq 1 4269 4).symm.trans thetaStep1_4269) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_4272 : (∑ i ∈ Nat.primesLE 4272, approxBitsHi i) = 778218 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 4272).trans prefix1_4273
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4273 : thetaFold 1 4273 128 = 20121 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4401 : thetaBlock 1 0 4401 = 798339 :=
  thetaBlock_increment prefix1_4273 ((thetaFold_eq 1 4273 128).symm.trans thetaStep1_4273) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4401 : thetaFold 1 4401 128 = 24857 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4529 : thetaBlock 1 0 4529 = 823196 :=
  thetaBlock_increment prefix1_4401 ((thetaFold_eq 1 4401 128).symm.trans thetaStep1_4401) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4529 : thetaFold 1 4529 74 = 10902 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4603 : thetaBlock 1 0 4603 = 834098 :=
  thetaBlock_increment prefix1_4529 ((thetaFold_eq 1 4529 74).symm.trans thetaStep1_4529) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_4602 : (∑ i ∈ Nat.primesLE 4602, approxBitsHi i) = 834098 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 4602).trans prefix1_4603
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4603 : thetaFold 1 4603 128 = 24980 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4731 : thetaBlock 1 0 4731 = 859078 :=
  thetaBlock_increment prefix1_4603 ((thetaFold_eq 1 4603 128).symm.trans thetaStep1_4603) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4731 : thetaFold 1 4731 128 = 18791 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4859 : thetaBlock 1 0 4859 = 877869 :=
  thetaBlock_increment prefix1_4731 ((thetaFold_eq 1 4731 128).symm.trans thetaStep1_4731) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4859 : thetaFold 1 4859 128 = 25139 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4987 : thetaBlock 1 0 4987 = 903008 :=
  thetaBlock_increment prefix1_4859 ((thetaFold_eq 1 4859 128).symm.trans thetaStep1_4859) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4987 : thetaFold 1 4987 12 = 3147 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_4999 : thetaBlock 1 0 4999 = 906155 :=
  thetaBlock_increment prefix1_4987 ((thetaFold_eq 1 4987 12).symm.trans thetaStep1_4987) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_4998 : (∑ i ∈ Nat.primesLE 4998, approxBitsHi i) = 906155 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 4998).trans prefix1_4999
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_4999 : thetaFold 1 4999 128 = 26792 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5127 : thetaBlock 1 0 5127 = 932947 :=
  thetaBlock_increment prefix1_4999 ((thetaFold_eq 1 4999 128).symm.trans thetaStep1_4999) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5127 : thetaFold 1 5127 128 = 18970 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5255 : thetaBlock 1 0 5255 = 951917 :=
  thetaBlock_increment prefix1_5127 ((thetaFold_eq 1 5127 128).symm.trans thetaStep1_5127) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5255 : thetaFold 1 5255 128 = 19023 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5383 : thetaBlock 1 0 5383 = 970940 :=
  thetaBlock_increment prefix1_5255 ((thetaFold_eq 1 5255 128).symm.trans thetaStep1_5255) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5383 : thetaFold 1 5383 100 = 23839 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5483 : thetaBlock 1 0 5483 = 994779 :=
  thetaBlock_increment prefix1_5383 ((thetaFold_eq 1 5383 100).symm.trans thetaStep1_5383) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_5482 : (∑ i ∈ Nat.primesLE 5482, approxBitsHi i) = 994779 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 5482).trans prefix1_5483
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5483 : thetaFold 1 5483 128 = 22295 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5611 : thetaBlock 1 0 5611 = 1017074 :=
  thetaBlock_increment prefix1_5483 ((thetaFold_eq 1 5483 128).symm.trans thetaStep1_5483) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5611 : thetaFold 1 5611 128 = 25548 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5739 : thetaBlock 1 0 5739 = 1042622 :=
  thetaBlock_increment prefix1_5611 ((thetaFold_eq 1 5611 128).symm.trans thetaStep1_5611) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5739 : thetaFold 1 5739 128 = 27224 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5867 : thetaBlock 1 0 5867 = 1069846 :=
  thetaBlock_increment prefix1_5739 ((thetaFold_eq 1 5739 128).symm.trans thetaStep1_5739) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5867 : thetaFold 1 5867 128 = 19265 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_5995 : thetaBlock 1 0 5995 = 1089111 :=
  thetaBlock_increment prefix1_5867 ((thetaFold_eq 1 5867 128).symm.trans thetaStep1_5867) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_5995 : thetaFold 1 5995 84 = 14473 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6079 : thetaBlock 1 0 6079 = 1103584 :=
  thetaBlock_increment prefix1_5995 ((thetaFold_eq 1 5995 84).symm.trans thetaStep1_5995) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_6078 : (∑ i ∈ Nat.primesLE 6078, approxBitsHi i) = 1103584 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 6078).trans prefix1_6079
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6079 : thetaFold 1 6079 128 = 24169 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6207 : thetaBlock 1 0 6207 = 1127753 :=
  thetaBlock_increment prefix1_6079 ((thetaFold_eq 1 6079 128).symm.trans thetaStep1_6079) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6207 : thetaFold 1 6207 128 = 27463 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6335 : thetaBlock 1 0 6335 = 1155216 :=
  thetaBlock_increment prefix1_6207 ((thetaFold_eq 1 6207 128).symm.trans thetaStep1_6207) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6335 : thetaFold 1 6335 128 = 22666 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6463 : thetaBlock 1 0 6463 = 1177882 :=
  thetaBlock_increment prefix1_6335 ((thetaFold_eq 1 6335 128).symm.trans thetaStep1_6335) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6463 : thetaFold 1 6463 128 = 22723 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6591 : thetaBlock 1 0 6591 = 1200605 :=
  thetaBlock_increment prefix1_6463 ((thetaFold_eq 1 6463 128).symm.trans thetaStep1_6463) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6591 : thetaFold 1 6591 128 = 22775 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6719 : thetaBlock 1 0 6719 = 1223380 :=
  thetaBlock_increment prefix1_6591 ((thetaFold_eq 1 6591 128).symm.trans thetaStep1_6591) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6719 : thetaFold 1 6719 74 = 13037 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6793 : thetaBlock 1 0 6793 = 1236417 :=
  thetaBlock_increment prefix1_6719 ((thetaFold_eq 1 6719 74).symm.trans thetaStep1_6719) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_6792 : (∑ i ∈ Nat.primesLE 6792, approxBitsHi i) = 1236417 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 6792).trans prefix1_6793
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6793 : thetaFold 1 6793 128 = 26111 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_6921 : thetaBlock 1 0 6921 = 1262528 :=
  thetaBlock_increment prefix1_6793 ((thetaFold_eq 1 6793 128).symm.trans thetaStep1_6793) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_6921 : thetaFold 1 6921 122 = 24538 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7043 : thetaBlock 1 0 7043 = 1287066 :=
  thetaBlock_increment prefix1_6921 ((thetaFold_eq 1 6921 122).symm.trans thetaStep1_6921) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7042 : (∑ i ∈ Nat.primesLE 7042, approxBitsHi i) = 1287066 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7042).trans prefix1_7043
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7043 : thetaFold 1 7043 78 = 9826 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7121 : thetaBlock 1 0 7121 = 1296892 :=
  thetaBlock_increment prefix1_7043 ((thetaFold_eq 1 7043 78).symm.trans thetaStep1_7043) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7120 : (∑ i ∈ Nat.primesLE 7120, approxBitsHi i) = 1296892 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7120).trans prefix1_7121
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7121 : thetaFold 1 7121 92 = 16402 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7213 : thetaBlock 1 0 7213 = 1313294 :=
  thetaBlock_increment prefix1_7121 ((thetaFold_eq 1 7121 92).symm.trans thetaStep1_7121) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7212 : (∑ i ∈ Nat.primesLE 7212, approxBitsHi i) = 1313294 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7212).trans prefix1_7213
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7213 : thetaFold 1 7213 108 = 18066 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7321 : thetaBlock 1 0 7321 = 1331360 :=
  thetaBlock_increment prefix1_7213 ((thetaFold_eq 1 7213 108).symm.trans thetaStep1_7213) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7320 : (∑ i ∈ Nat.primesLE 7320, approxBitsHi i) = 1331360 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7320).trans prefix1_7321
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7321 : thetaFold 1 7321 128 = 16455 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7449 : thetaBlock 1 0 7449 = 1347815 :=
  thetaBlock_increment prefix1_7321 ((thetaFold_eq 1 7321 128).symm.trans thetaStep1_7321) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7449 : thetaFold 1 7449 32 = 6591 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7481 : thetaBlock 1 0 7481 = 1354406 :=
  thetaBlock_increment prefix1_7449 ((thetaFold_eq 1 7449 32).symm.trans thetaStep1_7449) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7480 : (∑ i ∈ Nat.primesLE 7480, approxBitsHi i) = 1354406 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7480).trans prefix1_7481
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7481 : thetaFold 1 7481 126 = 32989 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7607 : thetaBlock 1 0 7607 = 1387395 :=
  thetaBlock_increment prefix1_7481 ((thetaFold_eq 1 7481 126).symm.trans thetaStep1_7481) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7606 : (∑ i ∈ Nat.primesLE 7606, approxBitsHi i) = 1387395 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7606).trans prefix1_7607
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7607 : thetaFold 1 7607 80 = 13219 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7687 : thetaBlock 1 0 7687 = 1400614 :=
  thetaBlock_increment prefix1_7607 ((thetaFold_eq 1 7607 80).symm.trans thetaStep1_7607) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7686 : (∑ i ∈ Nat.primesLE 7686, approxBitsHi i) = 1400614 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7686).trans prefix1_7687
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7687 : thetaFold 1 7687 54 = 11574 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7741 : thetaBlock 1 0 7741 = 1412188 :=
  thetaBlock_increment prefix1_7687 ((thetaFold_eq 1 7687 54).symm.trans thetaStep1_7687) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7740 : (∑ i ∈ Nat.primesLE 7740, approxBitsHi i) = 1412188 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7740).trans prefix1_7741
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7741 : thetaFold 1 7741 128 = 19870 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7869 : thetaBlock 1 0 7869 = 1432058 :=
  thetaBlock_increment prefix1_7741 ((thetaFold_eq 1 7741 128).symm.trans thetaStep1_7741) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7869 : thetaFold 1 7869 38 = 8290 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_7907 : thetaBlock 1 0 7907 = 1440348 :=
  thetaBlock_increment prefix1_7869 ((thetaFold_eq 1 7869 38).symm.trans thetaStep1_7869) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_7906 : (∑ i ∈ Nat.primesLE 7906, approxBitsHi i) = 1440348 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 7906).trans prefix1_7907
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_7907 : thetaFold 1 7907 128 = 19915 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8035 : thetaBlock 1 0 8035 = 1460263 :=
  thetaBlock_increment prefix1_7907 ((thetaFold_eq 1 7907 128).symm.trans thetaStep1_7907) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8035 : thetaFold 1 8035 76 = 14959 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8111 : thetaBlock 1 0 8111 = 1475222 :=
  thetaBlock_increment prefix1_8035 ((thetaFold_eq 1 8035 76).symm.trans thetaStep1_8035) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_8110 : (∑ i ∈ Nat.primesLE 8110, approxBitsHi i) = 1475222 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 8110).trans prefix1_8111
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8111 : thetaFold 1 8111 128 = 24974 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8239 : thetaBlock 1 0 8239 = 1500196 :=
  thetaBlock_increment prefix1_8111 ((thetaFold_eq 1 8111 128).symm.trans thetaStep1_8111) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8239 : thetaFold 1 8239 90 = 16669 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8329 : thetaBlock 1 0 8329 = 1516865 :=
  thetaBlock_increment prefix1_8239 ((thetaFold_eq 1 8239 90).symm.trans thetaStep1_8239) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_8328 : (∑ i ∈ Nat.primesLE 8328, approxBitsHi i) = 1516865 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 8328).trans prefix1_8329
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8329 : thetaFold 1 8329 128 = 21705 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8457 : thetaBlock 1 0 8457 = 1538570 :=
  thetaBlock_increment prefix1_8329 ((thetaFold_eq 1 8329 128).symm.trans thetaStep1_8329) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8457 : thetaFold 1 8457 128 = 20074 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8585 : thetaBlock 1 0 8585 = 1558644 :=
  thetaBlock_increment prefix1_8457 ((thetaFold_eq 1 8457 128).symm.trans thetaStep1_8457) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8585 : thetaFold 1 8585 24 = 3348 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8609 : thetaBlock 1 0 8609 = 1561992 :=
  thetaBlock_increment prefix1_8585 ((thetaFold_eq 1 8585 24).symm.trans thetaStep1_8585) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_8608 : (∑ i ∈ Nat.primesLE 8608, approxBitsHi i) = 1561992 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 8608).trans prefix1_8609
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8609 : thetaFold 1 8609 128 = 28488 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8737 : thetaBlock 1 0 8737 = 1590480 :=
  thetaBlock_increment prefix1_8609 ((thetaFold_eq 1 8609 128).symm.trans thetaStep1_8609) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8737 : thetaFold 1 8737 84 = 16775 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8821 : thetaBlock 1 0 8821 = 1607255 :=
  thetaBlock_increment prefix1_8737 ((thetaFold_eq 1 8737 84).symm.trans thetaStep1_8737) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_8820 : (∑ i ∈ Nat.primesLE 8820, approxBitsHi i) = 1607255 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 8820).trans prefix1_8821
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8821 : thetaFold 1 8821 66 = 13436 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_8887 : thetaBlock 1 0 8887 = 1620691 :=
  thetaBlock_increment prefix1_8821 ((thetaFold_eq 1 8821 66).symm.trans thetaStep1_8821) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_8886 : (∑ i ∈ Nat.primesLE 8886, approxBitsHi i) = 1620691 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 8886).trans prefix1_8887
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_8887 : thetaFold 1 8887 128 = 25221 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9015 : thetaBlock 1 0 9015 = 1645912 :=
  thetaBlock_increment prefix1_8887 ((thetaFold_eq 1 8887 128).symm.trans thetaStep1_8887) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9015 : thetaFold 1 9015 128 = 20214 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9143 : thetaBlock 1 0 9143 = 1666126 :=
  thetaBlock_increment prefix1_9015 ((thetaFold_eq 1 9015 128).symm.trans thetaStep1_9015) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9143 : thetaFold 1 9143 56 = 10115 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9199 : thetaBlock 1 0 9199 = 1676241 :=
  thetaBlock_increment prefix1_9143 ((thetaFold_eq 1 9143 56).symm.trans thetaStep1_9143) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_9198 : (∑ i ∈ Nat.primesLE 9198, approxBitsHi i) = 1676241 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 9198).trans prefix1_9199
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9199 : thetaFold 1 9199 128 = 25320 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9327 : thetaBlock 1 0 9327 = 1701561 :=
  thetaBlock_increment prefix1_9199 ((thetaFold_eq 1 9199 128).symm.trans thetaStep1_9199) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9327 : thetaFold 1 9327 128 = 27044 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9455 : thetaBlock 1 0 9455 = 1728605 :=
  thetaBlock_increment prefix1_9327 ((thetaFold_eq 1 9327 128).symm.trans thetaStep1_9327) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9455 : thetaFold 1 9455 66 = 13538 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9521 : thetaBlock 1 0 9521 = 1742143 :=
  thetaBlock_increment prefix1_9455 ((thetaFold_eq 1 9455 66).symm.trans thetaStep1_9455) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_9520 : (∑ i ∈ Nat.primesLE 9520, approxBitsHi i) = 1742143 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 9520).trans prefix1_9521
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9521 : thetaFold 1 9521 128 = 22027 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9649 : thetaBlock 1 0 9649 = 1764170 :=
  thetaBlock_increment prefix1_9521 ((thetaFold_eq 1 9521 128).symm.trans thetaStep1_9521) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9649 : thetaFold 1 9649 128 = 23748 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9777 : thetaBlock 1 0 9777 = 1787918 :=
  thetaBlock_increment prefix1_9649 ((thetaFold_eq 1 9649 128).symm.trans thetaStep1_9649) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9777 : thetaFold 1 9777 94 = 20384 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9871 : thetaBlock 1 0 9871 = 1808302 :=
  thetaBlock_increment prefix1_9777 ((thetaFold_eq 1 9777 94).symm.trans thetaStep1_9777) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_9870 : (∑ i ∈ Nat.primesLE 9870, approxBitsHi i) = 1808302 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 9870).trans prefix1_9871
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9871 : thetaFold 1 9871 128 = 20407 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_9999 : thetaBlock 1 0 9999 = 1828709 :=
  thetaBlock_increment prefix1_9871 ((thetaFold_eq 1 9871 128).symm.trans thetaStep1_9871) rfl
end FactorialSeparation
