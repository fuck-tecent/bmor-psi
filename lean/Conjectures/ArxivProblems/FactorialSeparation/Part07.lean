import Conjectures.ArxivProblems.FactorialSeparation.Part06

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2394 : (∑ i ∈ Nat.primesLE 2394, approxBitsLo i) = 433208 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2394).trans prefix0_2395
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2395 : thetaFold 0 2395 7 = 1436 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2402 : thetaBlock 0 0 2402 = 434644 :=
  thetaBlock_increment prefix0_2395 ((thetaFold_eq 0 2395 7).symm.trans thetaStep0_2395) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2401 : (∑ i ∈ Nat.primesLE 2401, approxBitsLo i) = 434644 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2401).trans prefix0_2402
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2402 : thetaFold 0 2402 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2405 : thetaBlock 0 0 2405 = 434644 :=
  thetaBlock_increment prefix0_2402 ((thetaFold_eq 0 2402 3).symm.trans thetaStep0_2402) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2404 : (∑ i ∈ Nat.primesLE 2404, approxBitsLo i) = 434644 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2404).trans prefix0_2405
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2405 : thetaFold 0 2405 36 = 5752 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2441 : thetaBlock 0 0 2441 = 440396 :=
  thetaBlock_increment prefix0_2405 ((thetaFold_eq 0 2405 36).symm.trans thetaStep0_2405) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2440 : (∑ i ∈ Nat.primesLE 2440, approxBitsLo i) = 440396 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2440).trans prefix0_2441
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2441 : thetaFold 0 2441 17 = 2878 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2458 : thetaBlock 0 0 2458 = 443274 :=
  thetaBlock_increment prefix0_2441 ((thetaFold_eq 0 2441 17).symm.trans thetaStep0_2441) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2457 : (∑ i ∈ Nat.primesLE 2457, approxBitsLo i) = 443274 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2457).trans prefix0_2458
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2458 : thetaFold 0 2458 10 = 2882 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2468 : thetaBlock 0 0 2468 = 446156 :=
  thetaBlock_increment prefix0_2458 ((thetaFold_eq 0 2458 10).symm.trans thetaStep0_2458) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2467 : (∑ i ∈ Nat.primesLE 2467, approxBitsLo i) = 446156 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2467).trans prefix0_2468
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2468 : thetaFold 0 2468 16 = 2884 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2484 : thetaBlock 0 0 2484 = 449040 :=
  thetaBlock_increment prefix0_2468 ((thetaFold_eq 0 2468 16).symm.trans thetaStep0_2468) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2483 : (∑ i ∈ Nat.primesLE 2483, approxBitsLo i) = 449040 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2483).trans prefix0_2484
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2484 : thetaFold 0 2484 10 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2494 : thetaBlock 0 0 2494 = 449040 :=
  thetaBlock_increment prefix0_2484 ((thetaFold_eq 0 2484 10).symm.trans thetaStep0_2484) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2493 : (∑ i ∈ Nat.primesLE 2493, approxBitsLo i) = 449040 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2493).trans prefix0_2494
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2494 : thetaFold 0 2494 6 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2500 : thetaBlock 0 0 2500 = 449040 :=
  thetaBlock_increment prefix0_2494 ((thetaFold_eq 0 2494 6).symm.trans thetaStep0_2494) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2499 : (∑ i ∈ Nat.primesLE 2499, approxBitsLo i) = 449040 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2499).trans prefix0_2500
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2500 : thetaFold 0 2500 36 = 4335 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2536 : thetaBlock 0 0 2536 = 453375 :=
  thetaBlock_increment prefix0_2500 ((thetaFold_eq 0 2500 36).symm.trans thetaStep0_2500) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2535 : (∑ i ∈ Nat.primesLE 2535, approxBitsLo i) = 453375 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2535).trans prefix0_2536
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2536 : thetaFold 0 2536 17 = 5788 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2553 : thetaBlock 0 0 2553 = 459163 :=
  thetaBlock_increment prefix0_2536 ((thetaFold_eq 0 2536 17).symm.trans thetaStep0_2536) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2552 : (∑ i ∈ Nat.primesLE 2552, approxBitsLo i) = 459163 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2552).trans prefix0_2553
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2553 : thetaFold 0 2553 10 = 1448 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2563 : thetaBlock 0 0 2563 = 460611 :=
  thetaBlock_increment prefix0_2553 ((thetaFold_eq 0 2553 10).symm.trans thetaStep0_2553) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2562 : (∑ i ∈ Nat.primesLE 2562, approxBitsLo i) = 460611 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2562).trans prefix0_2563
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2563 : thetaFold 0 2563 6 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2569 : thetaBlock 0 0 2569 = 460611 :=
  thetaBlock_increment prefix0_2563 ((thetaFold_eq 0 2563 6).symm.trans thetaStep0_2563) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2568 : (∑ i ∈ Nat.primesLE 2568, approxBitsLo i) = 460611 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2568).trans prefix0_2569
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2569 : thetaFold 0 2569 12 = 1450 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2581 : thetaBlock 0 0 2581 = 462061 :=
  thetaBlock_increment prefix0_2569 ((thetaFold_eq 0 2569 12).symm.trans thetaStep0_2569) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2580 : (∑ i ∈ Nat.primesLE 2580, approxBitsLo i) = 462061 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2580).trans prefix0_2581
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2581 : thetaFold 0 2581 55 = 8710 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2636 : thetaBlock 0 0 2636 = 470771 :=
  thetaBlock_increment prefix0_2581 ((thetaFold_eq 0 2581 55).symm.trans thetaStep0_2581) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2635 : (∑ i ∈ Nat.primesLE 2635, approxBitsLo i) = 470771 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2635).trans prefix0_2636
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2636 : thetaFold 0 2636 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2641 : thetaBlock 0 0 2641 = 470771 :=
  thetaBlock_increment prefix0_2636 ((thetaFold_eq 0 2636 5).symm.trans thetaStep0_2636) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2640 : (∑ i ∈ Nat.primesLE 2640, approxBitsLo i) = 470771 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2640).trans prefix0_2641
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2641 : thetaFold 0 2641 13 = 1454 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2654 : thetaBlock 0 0 2654 = 472225 :=
  thetaBlock_increment prefix0_2641 ((thetaFold_eq 0 2641 13).symm.trans thetaStep0_2641) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2653 : (∑ i ∈ Nat.primesLE 2653, approxBitsLo i) = 472225 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2653).trans prefix0_2654
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2654 : thetaFold 0 2654 5 = 1456 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2659 : thetaBlock 0 0 2659 = 473681 :=
  thetaBlock_increment prefix0_2654 ((thetaFold_eq 0 2654 5).symm.trans thetaStep0_2654) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2658 : (∑ i ∈ Nat.primesLE 2658, approxBitsLo i) = 473681 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2658).trans prefix0_2659
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2659 : thetaFold 0 2659 20 = 5825 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2679 : thetaBlock 0 0 2679 = 479506 :=
  thetaBlock_increment prefix0_2659 ((thetaFold_eq 0 2659 20).symm.trans thetaStep0_2659) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2678 : (∑ i ∈ Nat.primesLE 2678, approxBitsLo i) = 479506 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2678).trans prefix0_2679
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2679 : thetaFold 0 2679 10 = 2914 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2689 : thetaBlock 0 0 2689 = 482420 :=
  thetaBlock_increment prefix0_2679 ((thetaFold_eq 0 2679 10).symm.trans thetaStep0_2679) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2688 : (∑ i ∈ Nat.primesLE 2688, approxBitsLo i) = 482420 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2688).trans prefix0_2689
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2689 : thetaFold 0 2689 15 = 4374 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2704 : thetaBlock 0 0 2704 = 486794 :=
  thetaBlock_increment prefix0_2689 ((thetaFold_eq 0 2689 15).symm.trans thetaStep0_2689) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2703 : (∑ i ∈ Nat.primesLE 2703, approxBitsLo i) = 486794 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2703).trans prefix0_2704
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2704 : thetaFold 0 2704 33 = 8756 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2737 : thetaBlock 0 0 2737 = 495550 :=
  thetaBlock_increment prefix0_2704 ((thetaFold_eq 0 2704 33).symm.trans thetaStep0_2704) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2736 : (∑ i ∈ Nat.primesLE 2736, approxBitsLo i) = 495550 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2736).trans prefix0_2737
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2737 : thetaFold 0 2737 5 = 1461 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2742 : thetaBlock 0 0 2742 = 497011 :=
  thetaBlock_increment prefix0_2737 ((thetaFold_eq 0 2737 5).symm.trans thetaStep0_2737) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2741 : (∑ i ∈ Nat.primesLE 2741, approxBitsLo i) = 497011 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2741).trans prefix0_2742
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2742 : thetaFold 0 2742 35 = 4385 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2777 : thetaBlock 0 0 2777 = 501396 :=
  thetaBlock_increment prefix0_2742 ((thetaFold_eq 0 2742 35).symm.trans thetaStep0_2742) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2776 : (∑ i ∈ Nat.primesLE 2776, approxBitsLo i) = 501396 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2776).trans prefix0_2777
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2777 : thetaFold 0 2777 54 = 10251 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2831 : thetaBlock 0 0 2831 = 511647 :=
  thetaBlock_increment prefix0_2777 ((thetaFold_eq 0 2777 54).symm.trans thetaStep0_2777) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2830 : (∑ i ∈ Nat.primesLE 2830, approxBitsLo i) = 511647 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2830).trans prefix0_2831
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2831 : thetaFold 0 2831 39 = 8805 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2870 : thetaBlock 0 0 2870 = 520452 :=
  thetaBlock_increment prefix0_2831 ((thetaFold_eq 0 2831 39).symm.trans thetaStep0_2831) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2869 : (∑ i ∈ Nat.primesLE 2869, approxBitsLo i) = 520452 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2869).trans prefix0_2870
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2870 : thetaFold 0 2870 28 = 4410 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2898 : thetaBlock 0 0 2898 = 524862 :=
  thetaBlock_increment prefix0_2870 ((thetaFold_eq 0 2870 28).symm.trans thetaStep0_2870) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2897 : (∑ i ∈ Nat.primesLE 2897, approxBitsLo i) = 524862 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2897).trans prefix0_2898
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2898 : thetaFold 0 2898 43 = 7360 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2941 : thetaBlock 0 0 2941 = 532222 :=
  thetaBlock_increment prefix0_2898 ((thetaFold_eq 0 2898 43).symm.trans thetaStep0_2898) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2940 : (∑ i ∈ Nat.primesLE 2940, approxBitsLo i) = 532222 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2940).trans prefix0_2941
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2941 : thetaFold 0 2941 9 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2950 : thetaBlock 0 0 2950 = 532222 :=
  thetaBlock_increment prefix0_2941 ((thetaFold_eq 0 2941 9).symm.trans thetaStep0_2941) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2949 : (∑ i ∈ Nat.primesLE 2949, approxBitsLo i) = 532222 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2949).trans prefix0_2950
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2950 : thetaFold 0 2950 13 = 2950 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2963 : thetaBlock 0 0 2963 = 535172 :=
  thetaBlock_increment prefix0_2950 ((thetaFold_eq 0 2950 13).symm.trans thetaStep0_2950) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2962 : (∑ i ∈ Nat.primesLE 2962, approxBitsLo i) = 535172 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2962).trans prefix0_2963
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2963 : thetaFold 0 2963 8 = 2952 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2971 : thetaBlock 0 0 2971 = 538124 :=
  thetaBlock_increment prefix0_2963 ((thetaFold_eq 0 2963 8).symm.trans thetaStep0_2963) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2970 : (∑ i ∈ Nat.primesLE 2970, approxBitsLo i) = 538124 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2970).trans prefix0_2971
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2971 : thetaFold 0 2971 5 = 1476 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2976 : thetaBlock 0 0 2976 = 539600 :=
  thetaBlock_increment prefix0_2971 ((thetaFold_eq 0 2971 5).symm.trans thetaStep0_2971) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2975 : (∑ i ∈ Nat.primesLE 2975, approxBitsLo i) = 539600 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2975).trans prefix0_2976
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2976 : thetaFold 0 2976 26 = 2956 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3002 : thetaBlock 0 0 3002 = 542556 :=
  thetaBlock_increment prefix0_2976 ((thetaFold_eq 0 2976 26).symm.trans thetaStep0_2976) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3001 : (∑ i ∈ Nat.primesLE 3001, approxBitsLo i) = 542556 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3001).trans prefix0_3002
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3002 : thetaFold 0 3002 37 = 5913 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3039 : thetaBlock 0 0 3039 = 548469 :=
  thetaBlock_increment prefix0_3002 ((thetaFold_eq 0 3002 37).symm.trans thetaStep0_3002) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3038 : (∑ i ∈ Nat.primesLE 3038, approxBitsLo i) = 548469 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3038).trans prefix0_3039
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3039 : thetaFold 0 3039 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3040 : thetaBlock 0 0 3040 = 548469 :=
  thetaBlock_increment prefix0_3039 ((thetaFold_eq 0 3039 1).symm.trans thetaStep0_3039) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3039 : (∑ i ∈ Nat.primesLE 3039, approxBitsLo i) = 548469 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3039).trans prefix0_3040
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3040 : thetaFold 0 3040 27 = 4441 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3067 : thetaBlock 0 0 3067 = 552910 :=
  thetaBlock_increment prefix0_3040 ((thetaFold_eq 0 3040 27).symm.trans thetaStep0_3040) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3066 : (∑ i ∈ Nat.primesLE 3066, approxBitsLo i) = 552910 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3066).trans prefix0_3067
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3067 : thetaFold 0 3067 107 = 16329 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3174 : thetaBlock 0 0 3174 = 569239 :=
  thetaBlock_increment prefix0_3067 ((thetaFold_eq 0 3067 107).symm.trans thetaStep0_3067) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3173 : (∑ i ∈ Nat.primesLE 3173, approxBitsLo i) = 569239 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3173).trans prefix0_3174
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3174 : thetaFold 0 3174 10 = 1488 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3184 : thetaBlock 0 0 3184 = 570727 :=
  thetaBlock_increment prefix0_3174 ((thetaFold_eq 0 3174 10).symm.trans thetaStep0_3174) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3183 : (∑ i ∈ Nat.primesLE 3183, approxBitsLo i) = 570727 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3183).trans prefix0_3184
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3184 : thetaFold 0 3184 7 = 1489 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3191 : thetaBlock 0 0 3191 = 572216 :=
  thetaBlock_increment prefix0_3184 ((thetaFold_eq 0 3184 7).symm.trans thetaStep0_3184) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3190 : (∑ i ∈ Nat.primesLE 3190, approxBitsLo i) = 572216 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3190).trans prefix0_3191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3191 : thetaFold 0 3191 2 = 1489 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3193 : thetaBlock 0 0 3193 = 573705 :=
  thetaBlock_increment prefix0_3191 ((thetaFold_eq 0 3191 2).symm.trans thetaStep0_3191) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3192 : (∑ i ∈ Nat.primesLE 3192, approxBitsLo i) = 573705 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3192).trans prefix0_3193
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3193 : thetaFold 0 3193 98 = 14919 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3291 : thetaBlock 0 0 3291 = 588624 :=
  thetaBlock_increment prefix0_3193 ((thetaFold_eq 0 3193 98).symm.trans thetaStep0_3193) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3290 : (∑ i ∈ Nat.primesLE 3290, approxBitsLo i) = 588624 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3290).trans prefix0_3291
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3291 : thetaFold 0 3291 57 = 14962 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3348 : thetaBlock 0 0 3348 = 603586 :=
  thetaBlock_increment prefix0_3291 ((thetaFold_eq 0 3291 57).symm.trans thetaStep0_3291) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3347 : (∑ i ∈ Nat.primesLE 3347, approxBitsLo i) = 603586 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3347).trans prefix0_3348
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3348 : thetaFold 0 3348 47 = 8995 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3395 : thetaBlock 0 0 3395 = 612581 :=
  thetaBlock_increment prefix0_3348 ((thetaFold_eq 0 3348 47).symm.trans thetaStep0_3348) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3394 : (∑ i ∈ Nat.primesLE 3394, approxBitsLo i) = 612581 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3394).trans prefix0_3395
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3395 : thetaFold 0 3395 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3397 : thetaBlock 0 0 3397 = 612581 :=
  thetaBlock_increment prefix0_3395 ((thetaFold_eq 0 3395 2).symm.trans thetaStep0_3395) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3396 : (∑ i ∈ Nat.primesLE 3396, approxBitsLo i) = 612581 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3396).trans prefix0_3397
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3397 : thetaFold 0 3397 24 = 3003 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3421 : thetaBlock 0 0 3421 = 615584 :=
  thetaBlock_increment prefix0_3397 ((thetaFold_eq 0 3397 24).symm.trans thetaStep0_3397) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3420 : (∑ i ∈ Nat.primesLE 3420, approxBitsLo i) = 615584 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3420).trans prefix0_3421
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3421 : thetaFold 0 3421 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3425 : thetaBlock 0 0 3425 = 615584 :=
  thetaBlock_increment prefix0_3421 ((thetaFold_eq 0 3421 4).symm.trans thetaStep0_3421) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3424 : (∑ i ∈ Nat.primesLE 3424, approxBitsLo i) = 615584 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3424).trans prefix0_3425
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3425 : thetaFold 0 3425 52 = 10525 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3477 : thetaBlock 0 0 3477 = 626109 :=
  thetaBlock_increment prefix0_3425 ((thetaFold_eq 0 3425 52).symm.trans thetaStep0_3425) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3476 : (∑ i ∈ Nat.primesLE 3476, approxBitsLo i) = 626109 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3476).trans prefix0_3477
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3477 : thetaFold 0 3477 24 = 3012 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3501 : thetaBlock 0 0 3501 = 629121 :=
  thetaBlock_increment prefix0_3477 ((thetaFold_eq 0 3477 24).symm.trans thetaStep0_3477) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3500 : (∑ i ∈ Nat.primesLE 3500, approxBitsLo i) = 629121 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3500).trans prefix0_3501
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3501 : thetaFold 0 3501 21 = 3014 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3522 : thetaBlock 0 0 3522 = 632135 :=
  thetaBlock_increment prefix0_3501 ((thetaFold_eq 0 3501 21).symm.trans thetaStep0_3501) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3521 : (∑ i ∈ Nat.primesLE 3521, approxBitsLo i) = 632135 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3521).trans prefix0_3522
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3522 : thetaFold 0 3522 23 = 7540 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3545 : thetaBlock 0 0 3545 = 639675 :=
  thetaBlock_increment prefix0_3522 ((thetaFold_eq 0 3522 23).symm.trans thetaStep0_3522) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3544 : (∑ i ∈ Nat.primesLE 3544, approxBitsLo i) = 639675 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3544).trans prefix0_3545
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3545 : thetaFold 0 3545 16 = 4526 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3561 : thetaBlock 0 0 3561 = 644201 :=
  thetaBlock_increment prefix0_3545 ((thetaFold_eq 0 3545 16).symm.trans thetaStep0_3545) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3560 : (∑ i ∈ Nat.primesLE 3560, approxBitsLo i) = 644201 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3560).trans prefix0_3561
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3561 : thetaFold 0 3561 24 = 4530 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3585 : thetaBlock 0 0 3585 = 648731 :=
  thetaBlock_increment prefix0_3561 ((thetaFold_eq 0 3561 24).symm.trans thetaStep0_3561) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3584 : (∑ i ∈ Nat.primesLE 3584, approxBitsLo i) = 648731 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3584).trans prefix0_3585
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3585 : thetaFold 0 3585 22 = 1511 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3607 : thetaBlock 0 0 3607 = 650242 :=
  thetaBlock_increment prefix0_3585 ((thetaFold_eq 0 3585 22).symm.trans thetaStep0_3585) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3606 : (∑ i ∈ Nat.primesLE 3606, approxBitsLo i) = 650242 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3606).trans prefix0_3607
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3607 : thetaFold 0 3607 54 = 12100 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3661 : thetaBlock 0 0 3661 = 662342 :=
  thetaBlock_increment prefix0_3607 ((thetaFold_eq 0 3607 54).symm.trans thetaStep0_3607) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3660 : (∑ i ∈ Nat.primesLE 3660, approxBitsLo i) = 662342 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3660).trans prefix0_3661
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3661 : thetaFold 0 3661 26 = 4545 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3687 : thetaBlock 0 0 3687 = 666887 :=
  thetaBlock_increment prefix0_3661 ((thetaFold_eq 0 3661 26).symm.trans thetaStep0_3661) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3686 : (∑ i ∈ Nat.primesLE 3686, approxBitsLo i) = 666887 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3686).trans prefix0_3687
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3687 : thetaFold 0 3687 54 = 12137 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3741 : thetaBlock 0 0 3741 = 679024 :=
  thetaBlock_increment prefix0_3687 ((thetaFold_eq 0 3687 54).symm.trans thetaStep0_3687) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3740 : (∑ i ∈ Nat.primesLE 3740, approxBitsLo i) = 679024 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3740).trans prefix0_3741
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3741 : thetaFold 0 3741 33 = 4560 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3774 : thetaBlock 0 0 3774 = 683584 :=
  thetaBlock_increment prefix0_3741 ((thetaFold_eq 0 3741 33).symm.trans thetaStep0_3741) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3773 : (∑ i ∈ Nat.primesLE 3773, approxBitsLo i) = 683584 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3773).trans prefix0_3774
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3774 : thetaFold 0 3774 30 = 6083 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3804 : thetaBlock 0 0 3804 = 689667 :=
  thetaBlock_increment prefix0_3774 ((thetaFold_eq 0 3774 30).symm.trans thetaStep0_3774) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3803 : (∑ i ∈ Nat.primesLE 3803, approxBitsLo i) = 689667 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3803).trans prefix0_3804
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3804 : thetaFold 0 3804 23 = 3044 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3827 : thetaBlock 0 0 3827 = 692711 :=
  thetaBlock_increment prefix0_3804 ((thetaFold_eq 0 3804 23).symm.trans thetaStep0_3804) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3826 : (∑ i ∈ Nat.primesLE 3826, approxBitsLo i) = 692711 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3826).trans prefix0_3827
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3827 : thetaFold 0 3827 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3832 : thetaBlock 0 0 3832 = 692711 :=
  thetaBlock_increment prefix0_3827 ((thetaFold_eq 0 3827 5).symm.trans thetaStep0_3827) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3831 : (∑ i ∈ Nat.primesLE 3831, approxBitsLo i) = 692711 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3831).trans prefix0_3832
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3832 : thetaFold 0 3832 12 = 1523 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3844 : thetaBlock 0 0 3844 = 694234 :=
  thetaBlock_increment prefix0_3832 ((thetaFold_eq 0 3832 12).symm.trans thetaStep0_3832) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3843 : (∑ i ∈ Nat.primesLE 3843, approxBitsLo i) = 694234 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3843).trans prefix0_3844
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3844 : thetaFold 0 3844 27 = 6096 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3871 : thetaBlock 0 0 3871 = 700330 :=
  thetaBlock_increment prefix0_3844 ((thetaFold_eq 0 3844 27).symm.trans thetaStep0_3844) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3870 : (∑ i ∈ Nat.primesLE 3870, approxBitsLo i) = 700330 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3870).trans prefix0_3871
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3871 : thetaFold 0 3871 83 = 18321 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3954 : thetaBlock 0 0 3954 = 718651 :=
  thetaBlock_increment prefix0_3871 ((thetaFold_eq 0 3871 83).symm.trans thetaStep0_3871) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3953 : (∑ i ∈ Nat.primesLE 3953, approxBitsLo i) = 718651 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3953).trans prefix0_3954
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3954 : thetaFold 0 3954 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3961 : thetaBlock 0 0 3961 = 718651 :=
  thetaBlock_increment prefix0_3954 ((thetaFold_eq 0 3954 7).symm.trans thetaStep0_3954) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3960 : (∑ i ∈ Nat.primesLE 3960, approxBitsLo i) = 718651 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3960).trans prefix0_3961
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3961 : thetaFold 0 3961 19 = 1529 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_3980 : thetaBlock 0 0 3980 = 720180 :=
  thetaBlock_increment prefix0_3961 ((thetaFold_eq 0 3961 19).symm.trans thetaStep0_3961) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_3979 : (∑ i ∈ Nat.primesLE 3979, approxBitsLo i) = 720180 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 3979).trans prefix0_3980
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_3980 : thetaFold 0 3980 23 = 3061 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4003 : thetaBlock 0 0 4003 = 723241 :=
  thetaBlock_increment prefix0_3980 ((thetaFold_eq 0 3980 23).symm.trans thetaStep0_3980) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4002 : (∑ i ∈ Nat.primesLE 4002, approxBitsLo i) = 723241 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4002).trans prefix0_4003
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4003 : thetaFold 0 4003 53 = 12255 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4056 : thetaBlock 0 0 4056 = 735496 :=
  thetaBlock_increment prefix0_4003 ((thetaFold_eq 0 4003 53).symm.trans thetaStep0_4003) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4055 : (∑ i ∈ Nat.primesLE 4055, approxBitsLo i) = 735496 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4055).trans prefix0_4056
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4056 : thetaFold 0 4056 109 = 21501 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4165 : thetaBlock 0 0 4165 = 756997 :=
  thetaBlock_increment prefix0_4056 ((thetaFold_eq 0 4056 109).symm.trans thetaStep0_4056) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4164 : (∑ i ∈ Nat.primesLE 4164, approxBitsLo i) = 756997 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4164).trans prefix0_4165
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4165 : thetaFold 0 4165 89 = 15403 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4254 : thetaBlock 0 0 4254 = 772400 :=
  thetaBlock_increment prefix0_4165 ((thetaFold_eq 0 4165 89).symm.trans thetaStep0_4165) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4253 : (∑ i ∈ Nat.primesLE 4253, approxBitsLo i) = 772400 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4253).trans prefix0_4254
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4254 : thetaFold 0 4254 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4255 : thetaBlock 0 0 4255 = 772400 :=
  thetaBlock_increment prefix0_4254 ((thetaFold_eq 0 4254 1).symm.trans thetaStep0_4254) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4254 : (∑ i ∈ Nat.primesLE 4254, approxBitsLo i) = 772400 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4254).trans prefix0_4255
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4255 : thetaFold 0 4255 50 = 10803 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4305 : thetaBlock 0 0 4305 = 783203 :=
  thetaBlock_increment prefix0_4255 ((thetaFold_eq 0 4255 50).symm.trans thetaStep0_4255) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4304 : (∑ i ∈ Nat.primesLE 4304, approxBitsLo i) = 783203 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4304).trans prefix0_4305
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4305 : thetaFold 0 4305 41 = 4635 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4346 : thetaBlock 0 0 4346 = 787838 :=
  thetaBlock_increment prefix0_4305 ((thetaFold_eq 0 4305 41).symm.trans thetaStep0_4305) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4345 : (∑ i ∈ Nat.primesLE 4345, approxBitsLo i) = 787838 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4345).trans prefix0_4346
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4346 : thetaFold 0 4346 65 = 10830 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4411 : thetaBlock 0 0 4411 = 798668 :=
  thetaBlock_increment prefix0_4346 ((thetaFold_eq 0 4346 65).symm.trans thetaStep0_4346) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4410 : (∑ i ∈ Nat.primesLE 4410, approxBitsLo i) = 798668 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4410).trans prefix0_4411
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4411 : thetaFold 0 4411 33 = 4647 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4444 : thetaBlock 0 0 4444 = 803315 :=
  thetaBlock_increment prefix0_4411 ((thetaFold_eq 0 4411 33).symm.trans thetaStep0_4411) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4443 : (∑ i ∈ Nat.primesLE 4443, approxBitsLo i) = 803315 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4443).trans prefix0_4444
end FactorialSeparation
