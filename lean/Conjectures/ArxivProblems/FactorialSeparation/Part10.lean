import Conjectures.ArxivProblems.FactorialSeparation.Part09

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_9999 : thetaFold 1 9999 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10000 : thetaBlock 1 0 10000 = 1828709 :=
  thetaBlock_increment prefix1_9999 ((thetaFold_eq 1 9999 1).symm.trans thetaStep1_9999) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_9999 : (∑ i ∈ Nat.primesLE 9999, approxBitsHi i) = 1828709 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 9999).trans prefix1_10000
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10000 : thetaFold 1 10000 128 = 22135 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10128 : thetaBlock 1 0 10128 = 1850844 :=
  thetaBlock_increment prefix1_10000 ((thetaFold_eq 1 10000 128).symm.trans thetaStep1_10000) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10128 : thetaFold 1 10128 128 = 25586 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10256 : thetaBlock 1 0 10256 = 1876430 :=
  thetaBlock_increment prefix1_10128 ((thetaFold_eq 1 10128 128).symm.trans thetaStep1_10128) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10256 : thetaFold 1 10256 17 = 5121 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10273 : thetaBlock 1 0 10273 = 1881551 :=
  thetaBlock_increment prefix1_10256 ((thetaFold_eq 1 10256 17).symm.trans thetaStep1_10256) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_10272 : (∑ i ∈ Nat.primesLE 10272, approxBitsHi i) = 1881551 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 10272).trans prefix1_10273
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10273 : thetaFold 1 10273 128 = 23911 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10401 : thetaBlock 1 0 10401 = 1905462 :=
  thetaBlock_increment prefix1_10273 ((thetaFold_eq 1 10273 128).symm.trans thetaStep1_10273) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10401 : thetaFold 1 10401 128 = 20521 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10529 : thetaBlock 1 0 10529 = 1925983 :=
  thetaBlock_increment prefix1_10401 ((thetaFold_eq 1 10401 128).symm.trans thetaStep1_10401) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10529 : thetaFold 1 10529 128 = 22267 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10657 : thetaBlock 1 0 10657 = 1948250 :=
  thetaBlock_increment prefix1_10529 ((thetaFold_eq 1 10529 128).symm.trans thetaStep1_10529) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10657 : thetaFold 1 10657 96 = 18861 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10753 : thetaBlock 1 0 10753 = 1967111 :=
  thetaBlock_increment prefix1_10657 ((thetaFold_eq 1 10657 96).symm.trans thetaStep1_10657) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_10752 : (∑ i ∈ Nat.primesLE 10752, approxBitsHi i) = 1967111 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 10752).trans prefix1_10753
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10753 : thetaFold 1 10753 128 = 20599 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_10881 : thetaBlock 1 0 10881 = 1987710 :=
  thetaBlock_increment prefix1_10753 ((thetaFold_eq 1 10753 128).symm.trans thetaStep1_10753) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_10881 : thetaFold 1 10881 128 = 24059 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11009 : thetaBlock 1 0 11009 = 2011769 :=
  thetaBlock_increment prefix1_10881 ((thetaFold_eq 1 10881 128).symm.trans thetaStep1_10881) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11009 : thetaFold 1 11009 128 = 22367 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11137 : thetaBlock 1 0 11137 = 2034136 :=
  thetaBlock_increment prefix1_11009 ((thetaFold_eq 1 11009 128).symm.trans thetaStep1_11009) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11137 : thetaFold 1 11137 128 = 22392 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11265 : thetaBlock 1 0 11265 = 2056528 :=
  thetaBlock_increment prefix1_11137 ((thetaFold_eq 1 11137 128).symm.trans thetaStep1_11137) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11265 : thetaFold 1 11265 56 = 10344 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11321 : thetaBlock 1 0 11321 = 2066872 :=
  thetaBlock_increment prefix1_11265 ((thetaFold_eq 1 11265 56).symm.trans thetaStep1_11265) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_11320 : (∑ i ∈ Nat.primesLE 11320, approxBitsHi i) = 2066872 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 11320).trans prefix1_11321
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11321 : thetaFold 1 11321 128 = 22431 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11449 : thetaBlock 1 0 11449 = 2089303 :=
  thetaBlock_increment prefix1_11321 ((thetaFold_eq 1 11321 128).symm.trans thetaStep1_11321) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11449 : thetaFold 1 11449 128 = 19000 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11577 : thetaBlock 1 0 11577 = 2108303 :=
  thetaBlock_increment prefix1_11449 ((thetaFold_eq 1 11449 128).symm.trans thetaStep1_11449) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11577 : thetaFold 1 11577 128 = 22488 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11705 : thetaBlock 1 0 11705 = 2130791 :=
  thetaBlock_increment prefix1_11577 ((thetaFold_eq 1 11577 128).symm.trans thetaStep1_11577) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11705 : thetaFold 1 11705 128 = 24258 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11833 : thetaBlock 1 0 11833 = 2155049 :=
  thetaBlock_increment prefix1_11705 ((thetaFold_eq 1 11705 128).symm.trans thetaStep1_11705) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11833 : thetaFold 1 11833 128 = 26016 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_11961 : thetaBlock 1 0 11961 = 2181065 :=
  thetaBlock_increment prefix1_11833 ((thetaFold_eq 1 11833 128).symm.trans thetaStep1_11833) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_11961 : thetaFold 1 11961 46 = 6940 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12007 : thetaBlock 1 0 12007 = 2188005 :=
  thetaBlock_increment prefix1_11961 ((thetaFold_eq 1 11961 46).symm.trans thetaStep1_11961) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_12006 : (∑ i ∈ Nat.primesLE 12006, approxBitsHi i) = 2188005 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 12006).trans prefix1_12007
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12007 : thetaFold 1 12007 128 = 24308 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12135 : thetaBlock 1 0 12135 = 2212313 :=
  thetaBlock_increment prefix1_12007 ((thetaFold_eq 1 12007 128).symm.trans thetaStep1_12007) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12135 : thetaFold 1 12135 128 = 22596 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12263 : thetaBlock 1 0 12263 = 2234909 :=
  thetaBlock_increment prefix1_12135 ((thetaFold_eq 1 12135 128).symm.trans thetaStep1_12135) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12263 : thetaFold 1 12263 128 = 22619 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12391 : thetaBlock 1 0 12391 = 2257528 :=
  thetaBlock_increment prefix1_12263 ((thetaFold_eq 1 12263 128).symm.trans thetaStep1_12263) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12391 : thetaFold 1 12391 128 = 29616 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12519 : thetaBlock 1 0 12519 = 2287144 :=
  thetaBlock_increment prefix1_12391 ((thetaFold_eq 1 12391 128).symm.trans thetaStep1_12391) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12519 : thetaFold 1 12519 128 = 26162 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12647 : thetaBlock 1 0 12647 = 2313306 :=
  thetaBlock_increment prefix1_12519 ((thetaFold_eq 1 12519 128).symm.trans thetaStep1_12519) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12647 : thetaFold 1 12647 116 = 20951 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12763 : thetaBlock 1 0 12763 = 2334257 :=
  thetaBlock_increment prefix1_12647 ((thetaFold_eq 1 12647 116).symm.trans thetaStep1_12647) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_12762 : (∑ i ∈ Nat.primesLE 12762, approxBitsHi i) = 2334257 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 12762).trans prefix1_12763
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12763 : thetaFold 1 12763 128 = 19225 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_12891 : thetaBlock 1 0 12891 = 2353482 :=
  thetaBlock_increment prefix1_12763 ((thetaFold_eq 1 12763 128).symm.trans thetaStep1_12763) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_12891 : thetaFold 1 12891 128 = 31497 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13019 : thetaBlock 1 0 13019 = 2384979 :=
  thetaBlock_increment prefix1_12891 ((thetaFold_eq 1 12891 128).symm.trans thetaStep1_12891) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13019 : thetaFold 1 13019 128 = 19263 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13147 : thetaBlock 1 0 13147 = 2404242 :=
  thetaBlock_increment prefix1_13019 ((thetaFold_eq 1 13019 128).symm.trans thetaStep1_13019) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13147 : thetaFold 1 13147 128 = 26291 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13275 : thetaBlock 1 0 13275 = 2430533 :=
  thetaBlock_increment prefix1_13147 ((thetaFold_eq 1 13147 128).symm.trans thetaStep1_13147) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13275 : thetaFold 1 13275 128 = 21060 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13403 : thetaBlock 1 0 13403 = 2451593 :=
  thetaBlock_increment prefix1_13275 ((thetaFold_eq 1 13275 128).symm.trans thetaStep1_13275) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13403 : thetaFold 1 13403 128 = 22840 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13531 : thetaBlock 1 0 13531 = 2474433 :=
  thetaBlock_increment prefix1_13403 ((thetaFold_eq 1 13403 128).symm.trans thetaStep1_13403) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13531 : thetaFold 1 13531 128 = 19346 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13659 : thetaBlock 1 0 13659 = 2493779 :=
  thetaBlock_increment prefix1_13531 ((thetaFold_eq 1 13531 128).symm.trans thetaStep1_13531) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13659 : thetaFold 1 13659 22 = 3518 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13681 : thetaBlock 1 0 13681 = 2497297 :=
  thetaBlock_increment prefix1_13659 ((thetaFold_eq 1 13659 22).symm.trans thetaStep1_13659) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_13680 : (∑ i ∈ Nat.primesLE 13680, approxBitsHi i) = 2497297 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 13680).trans prefix1_13681
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13681 : thetaFold 1 13681 128 = 31681 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13809 : thetaBlock 1 0 13809 = 2528978 :=
  thetaBlock_increment prefix1_13681 ((thetaFold_eq 1 13681 128).symm.trans thetaStep1_13681) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13809 : thetaFold 1 13809 128 = 26437 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_13937 : thetaBlock 1 0 13937 = 2555415 :=
  thetaBlock_increment prefix1_13809 ((thetaFold_eq 1 13809 128).symm.trans thetaStep1_13809) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_13937 : thetaFold 1 13937 128 = 17644 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14065 : thetaBlock 1 0 14065 = 2573059 :=
  thetaBlock_increment prefix1_13937 ((thetaFold_eq 1 13937 128).symm.trans thetaStep1_13937) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14065 : thetaFold 1 14065 128 = 19420 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14193 : thetaBlock 1 0 14193 = 2592479 :=
  thetaBlock_increment prefix1_14065 ((thetaFold_eq 1 14065 128).symm.trans thetaStep1_14065) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14193 : thetaFold 1 14193 128 = 15904 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14321 : thetaBlock 1 0 14321 = 2608383 :=
  thetaBlock_increment prefix1_14193 ((thetaFold_eq 1 14193 128).symm.trans thetaStep1_14193) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14321 : thetaFold 1 14321 128 = 28301 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14449 : thetaBlock 1 0 14449 = 2636684 :=
  thetaBlock_increment prefix1_14321 ((thetaFold_eq 1 14321 128).symm.trans thetaStep1_14321) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14449 : thetaFold 1 14449 128 = 24786 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14577 : thetaBlock 1 0 14577 = 2661470 :=
  thetaBlock_increment prefix1_14449 ((thetaFold_eq 1 14449 128).symm.trans thetaStep1_14449) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14577 : thetaFold 1 14577 128 = 21267 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14705 : thetaBlock 1 0 14705 = 2682737 :=
  thetaBlock_increment prefix1_14577 ((thetaFold_eq 1 14577 128).symm.trans thetaStep1_14577) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14705 : thetaFold 1 14705 42 = 10642 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14747 : thetaBlock 1 0 14747 = 2693379 :=
  thetaBlock_increment prefix1_14705 ((thetaFold_eq 1 14705 42).symm.trans thetaStep1_14705) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_14746 : (∑ i ∈ Nat.primesLE 14746, approxBitsHi i) = 2693379 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 14746).trans prefix1_14747
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14747 : thetaFold 1 14747 128 = 28387 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_14875 : thetaBlock 1 0 14875 = 2721766 :=
  thetaBlock_increment prefix1_14747 ((thetaFold_eq 1 14747 128).symm.trans thetaStep1_14747) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_14875 : thetaFold 1 14875 128 = 21309 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15003 : thetaBlock 1 0 15003 = 2743075 :=
  thetaBlock_increment prefix1_14875 ((thetaFold_eq 1 14875 128).symm.trans thetaStep1_14875) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15003 : thetaFold 1 15003 128 = 21326 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15131 : thetaBlock 1 0 15131 = 2764401 :=
  thetaBlock_increment prefix1_15003 ((thetaFold_eq 1 15003 128).symm.trans thetaStep1_15003) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15131 : thetaFold 1 15131 128 = 23124 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15259 : thetaBlock 1 0 15259 = 2787525 :=
  thetaBlock_increment prefix1_15131 ((thetaFold_eq 1 15131 128).symm.trans thetaStep1_15131) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15259 : thetaFold 1 15259 128 = 33832 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15387 : thetaBlock 1 0 15387 = 2821357 :=
  thetaBlock_increment prefix1_15259 ((thetaFold_eq 1 15259 128).symm.trans thetaStep1_15259) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15387 : thetaFold 1 15387 128 = 23166 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15515 : thetaBlock 1 0 15515 = 2844523 :=
  thetaBlock_increment prefix1_15387 ((thetaFold_eq 1 15387 128).symm.trans thetaStep1_15387) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15515 : thetaFold 1 15515 128 = 21405 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15643 : thetaBlock 1 0 15643 = 2865928 :=
  thetaBlock_increment prefix1_15515 ((thetaFold_eq 1 15515 128).symm.trans thetaStep1_15515) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15643 : thetaFold 1 15643 128 = 28556 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15771 : thetaBlock 1 0 15771 = 2894484 :=
  thetaBlock_increment prefix1_15643 ((thetaFold_eq 1 15643 128).symm.trans thetaStep1_15643) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15771 : thetaFold 1 15771 128 = 23226 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15899 : thetaBlock 1 0 15899 = 2917710 :=
  thetaBlock_increment prefix1_15771 ((thetaFold_eq 1 15771 128).symm.trans thetaStep1_15771) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15899 : thetaFold 1 15899 20 = 5361 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_15919 : thetaBlock 1 0 15919 = 2923071 :=
  thetaBlock_increment prefix1_15899 ((thetaFold_eq 1 15899 20).symm.trans thetaStep1_15899) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_15918 : (∑ i ∈ Nat.primesLE 15918, approxBitsHi i) = 2923071 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 15918).trans prefix1_15919
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_15919 : thetaFold 1 15919 128 = 17881 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16047 : thetaBlock 1 0 16047 = 2940952 :=
  thetaBlock_increment prefix1_15919 ((thetaFold_eq 1 15919 128).symm.trans thetaStep1_15919) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16047 : thetaFold 1 16047 128 = 25057 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16175 : thetaBlock 1 0 16175 = 2966009 :=
  thetaBlock_increment prefix1_16047 ((thetaFold_eq 1 16047 128).symm.trans thetaStep1_16047) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16175 : thetaFold 1 16175 128 = 23283 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16303 : thetaBlock 1 0 16303 = 2989292 :=
  thetaBlock_increment prefix1_16175 ((thetaFold_eq 1 16175 128).symm.trans thetaStep1_16175) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16303 : thetaFold 1 16303 128 = 21519 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16431 : thetaBlock 1 0 16431 = 3010811 :=
  thetaBlock_increment prefix1_16303 ((thetaFold_eq 1 16303 128).symm.trans thetaStep1_16303) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16431 : thetaFold 1 16431 128 = 21532 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16559 : thetaBlock 1 0 16559 = 3032343 :=
  thetaBlock_increment prefix1_16431 ((thetaFold_eq 1 16431 128).symm.trans thetaStep1_16431) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16559 : thetaFold 1 16559 128 = 23345 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16687 : thetaBlock 1 0 16687 = 3055688 :=
  thetaBlock_increment prefix1_16559 ((thetaFold_eq 1 16559 128).symm.trans thetaStep1_16559) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16687 : thetaFold 1 16687 128 = 19769 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16815 : thetaBlock 1 0 16815 = 3075457 :=
  thetaBlock_increment prefix1_16687 ((thetaFold_eq 1 16687 128).symm.trans thetaStep1_16687) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16815 : thetaFold 1 16815 128 = 25184 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_16943 : thetaBlock 1 0 16943 = 3100641 :=
  thetaBlock_increment prefix1_16815 ((thetaFold_eq 1 16815 128).symm.trans thetaStep1_16815) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_16943 : thetaFold 1 16943 128 = 25206 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17071 : thetaBlock 1 0 17071 = 3125847 :=
  thetaBlock_increment prefix1_16943 ((thetaFold_eq 1 16943 128).symm.trans thetaStep1_16943) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17071 : thetaFold 1 17071 128 = 21617 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17199 : thetaBlock 1 0 17199 = 3147464 :=
  thetaBlock_increment prefix1_17071 ((thetaFold_eq 1 17071 128).symm.trans thetaStep1_17071) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17199 : thetaFold 1 17199 128 = 19832 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17327 : thetaBlock 1 0 17327 = 3167296 :=
  thetaBlock_increment prefix1_17199 ((thetaFold_eq 1 17199 128).symm.trans thetaStep1_17199) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17327 : thetaFold 1 17327 56 = 10824 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17383 : thetaBlock 1 0 17383 = 3178120 :=
  thetaBlock_increment prefix1_17327 ((thetaFold_eq 1 17327 56).symm.trans thetaStep1_17327) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_17382 : (∑ i ∈ Nat.primesLE 17382, approxBitsHi i) = 3178120 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 17382).trans prefix1_17383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17383 : thetaFold 1 17383 128 = 32485 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17511 : thetaBlock 1 0 17511 = 3210605 :=
  thetaBlock_increment prefix1_17383 ((thetaFold_eq 1 17383 128).symm.trans thetaStep1_17383) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17511 : thetaFold 1 17511 128 = 21671 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17639 : thetaBlock 1 0 17639 = 3232276 :=
  thetaBlock_increment prefix1_17511 ((thetaFold_eq 1 17511 128).symm.trans thetaStep1_17511) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17639 : thetaFold 1 17639 128 = 21692 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17767 : thetaBlock 1 0 17767 = 3253968 :=
  thetaBlock_increment prefix1_17639 ((thetaFold_eq 1 17639 128).symm.trans thetaStep1_17639) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17767 : thetaFold 1 17767 128 = 19896 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_17895 : thetaBlock 1 0 17895 = 3273864 :=
  thetaBlock_increment prefix1_17767 ((thetaFold_eq 1 17767 128).symm.trans thetaStep1_17767) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_17895 : thetaFold 1 17895 128 = 27147 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18023 : thetaBlock 1 0 18023 = 3301011 :=
  thetaBlock_increment prefix1_17895 ((thetaFold_eq 1 17895 128).symm.trans thetaStep1_17895) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18023 : thetaFold 1 18023 128 = 28986 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18151 : thetaBlock 1 0 18151 = 3329997 :=
  thetaBlock_increment prefix1_18023 ((thetaFold_eq 1 18023 128).symm.trans thetaStep1_18023) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18151 : thetaFold 1 18151 128 = 23568 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18279 : thetaBlock 1 0 18279 = 3353565 :=
  thetaBlock_increment prefix1_18151 ((thetaFold_eq 1 18151 128).symm.trans thetaStep1_18151) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18279 : thetaFold 1 18279 128 = 25393 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18407 : thetaBlock 1 0 18407 = 3378958 :=
  thetaBlock_increment prefix1_18279 ((thetaFold_eq 1 18279 128).symm.trans thetaStep1_18279) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18407 : thetaFold 1 18407 128 = 25420 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18535 : thetaBlock 1 0 18535 = 3404378 :=
  thetaBlock_increment prefix1_18407 ((thetaFold_eq 1 18407 128).symm.trans thetaStep1_18407) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18535 : thetaFold 1 18535 128 = 16350 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18663 : thetaBlock 1 0 18663 = 3420728 :=
  thetaBlock_increment prefix1_18535 ((thetaFold_eq 1 18535 128).symm.trans thetaStep1_18535) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18663 : thetaFold 1 18663 128 = 21814 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18791 : thetaBlock 1 0 18791 = 3442542 :=
  thetaBlock_increment prefix1_18663 ((thetaFold_eq 1 18663 128).symm.trans thetaStep1_18663) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18791 : thetaFold 1 18791 128 = 18187 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_18919 : thetaBlock 1 0 18919 = 3460729 :=
  thetaBlock_increment prefix1_18791 ((thetaFold_eq 1 18791 128).symm.trans thetaStep1_18791) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_18919 : thetaFold 1 18919 128 = 18208 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19047 : thetaBlock 1 0 19047 = 3478937 :=
  thetaBlock_increment prefix1_18919 ((thetaFold_eq 1 18919 128).symm.trans thetaStep1_18919) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19047 : thetaFold 1 19047 110 = 16396 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19157 : thetaBlock 1 0 19157 = 3495333 :=
  thetaBlock_increment prefix1_19047 ((thetaFold_eq 1 19047 110).symm.trans thetaStep1_19047) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_19156 : (∑ i ∈ Nat.primesLE 19156, approxBitsHi i) = 3495333 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 19156).trans prefix1_19157
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19157 : thetaFold 1 19157 128 = 25518 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19285 : thetaBlock 1 0 19285 = 3520851 :=
  thetaBlock_increment prefix1_19157 ((thetaFold_eq 1 19157 128).symm.trans thetaStep1_19157) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19285 : thetaFold 1 19285 128 = 20060 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19413 : thetaBlock 1 0 19413 = 3540911 :=
  thetaBlock_increment prefix1_19285 ((thetaFold_eq 1 19285 128).symm.trans thetaStep1_19285) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19413 : thetaFold 1 19413 128 = 32842 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19541 : thetaBlock 1 0 19541 = 3573753 :=
  thetaBlock_increment prefix1_19413 ((thetaFold_eq 1 19413 128).symm.trans thetaStep1_19413) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19541 : thetaFold 1 19541 128 = 20083 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19669 : thetaBlock 1 0 19669 = 3593836 :=
  thetaBlock_increment prefix1_19541 ((thetaFold_eq 1 19541 128).symm.trans thetaStep1_19541) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19669 : thetaFold 1 19669 128 = 25587 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19797 : thetaBlock 1 0 19797 = 3619423 :=
  thetaBlock_increment prefix1_19669 ((thetaFold_eq 1 19669 128).symm.trans thetaStep1_19669) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19797 : thetaFold 1 19797 128 = 21945 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_19925 : thetaBlock 1 0 19925 = 3641368 :=
  thetaBlock_increment prefix1_19797 ((thetaFold_eq 1 19797 128).symm.trans thetaStep1_19797) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_19925 : thetaFold 1 19925 128 = 29275 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20053 : thetaBlock 1 0 20053 = 3670643 :=
  thetaBlock_increment prefix1_19925 ((thetaFold_eq 1 19925 128).symm.trans thetaStep1_19925) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20053 : thetaFold 1 20053 128 = 27462 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20181 : thetaBlock 1 0 20181 = 3698105 :=
  thetaBlock_increment prefix1_20053 ((thetaFold_eq 1 20053 128).symm.trans thetaStep1_20053) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20181 : thetaFold 1 20181 128 = 18324 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20309 : thetaBlock 1 0 20309 = 3716429 :=
  thetaBlock_increment prefix1_20181 ((thetaFold_eq 1 20181 128).symm.trans thetaStep1_20181) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20309 : thetaFold 1 20309 128 = 27505 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20437 : thetaBlock 1 0 20437 = 3743934 :=
  thetaBlock_increment prefix1_20309 ((thetaFold_eq 1 20309 128).symm.trans thetaStep1_20309) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20437 : thetaFold 1 20437 128 = 23851 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20565 : thetaBlock 1 0 20565 = 3767785 :=
  thetaBlock_increment prefix1_20437 ((thetaFold_eq 1 20437 128).symm.trans thetaStep1_20437) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20565 : thetaFold 1 20565 128 = 14686 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20693 : thetaBlock 1 0 20693 = 3782471 :=
  thetaBlock_increment prefix1_20565 ((thetaFold_eq 1 20565 128).symm.trans thetaStep1_20565) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20693 : thetaFold 1 20693 128 = 27550 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20821 : thetaBlock 1 0 20821 = 3810021 :=
  thetaBlock_increment prefix1_20693 ((thetaFold_eq 1 20693 128).symm.trans thetaStep1_20693) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20821 : thetaFold 1 20821 128 = 22054 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_20949 : thetaBlock 1 0 20949 = 3832075 :=
  thetaBlock_increment prefix1_20821 ((thetaFold_eq 1 20821 128).symm.trans thetaStep1_20821) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_20949 : thetaFold 1 20949 128 = 25742 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21077 : thetaBlock 1 0 21077 = 3857817 :=
  thetaBlock_increment prefix1_20949 ((thetaFold_eq 1 20949 128).symm.trans thetaStep1_20949) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21077 : thetaFold 1 21077 128 = 25768 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21205 : thetaBlock 1 0 21205 = 3883585 :=
  thetaBlock_increment prefix1_21077 ((thetaFold_eq 1 21077 128).symm.trans thetaStep1_21077) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21205 : thetaFold 1 21205 64 = 7364 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21269 : thetaBlock 1 0 21269 = 3890949 :=
  thetaBlock_increment prefix1_21205 ((thetaFold_eq 1 21205 64).symm.trans thetaStep1_21205) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut1_21268 : (∑ i ∈ Nat.primesLE 21268, approxBitsHi i) = 3890949 := by simpa only [thetaCoeff, show (1:ℕ) ≠ 0 by decide, if_false] using (thetaBlock_prefix 1 21268).trans prefix1_21269
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21269 : thetaFold 1 21269 128 = 23950 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21397 : thetaBlock 1 0 21397 = 3914899 :=
  thetaBlock_increment prefix1_21269 ((thetaFold_eq 1 21269 128).symm.trans thetaStep1_21269) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21397 : thetaFold 1 21397 128 = 27648 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21525 : thetaBlock 1 0 21525 = 3942547 :=
  thetaBlock_increment prefix1_21397 ((thetaFold_eq 1 21397 128).symm.trans thetaStep1_21397) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21525 : thetaFold 1 21525 128 = 27662 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21653 : thetaBlock 1 0 21653 = 3970209 :=
  thetaBlock_increment prefix1_21525 ((thetaFold_eq 1 21525 128).symm.trans thetaStep1_21525) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21653 : thetaFold 1 21653 128 = 22142 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21781 : thetaBlock 1 0 21781 = 3992351 :=
  thetaBlock_increment prefix1_21653 ((thetaFold_eq 1 21653 128).symm.trans thetaStep1_21653) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21781 : thetaFold 1 21781 128 = 23999 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_21909 : thetaBlock 1 0 21909 = 4016350 :=
  thetaBlock_increment prefix1_21781 ((thetaFold_eq 1 21781 128).symm.trans thetaStep1_21781) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_21909 : thetaFold 1 21909 128 = 22166 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22037 : thetaBlock 1 0 22037 = 4038516 :=
  thetaBlock_increment prefix1_21909 ((thetaFold_eq 1 21909 128).symm.trans thetaStep1_21909) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22037 : thetaFold 1 22037 128 = 33268 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22165 : thetaBlock 1 0 22165 = 4071784 :=
  thetaBlock_increment prefix1_22037 ((thetaFold_eq 1 22037 128).symm.trans thetaStep1_22037) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22165 : thetaFold 1 22165 128 = 22193 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22293 : thetaBlock 1 0 22293 = 4093977 :=
  thetaBlock_increment prefix1_22165 ((thetaFold_eq 1 22165 128).symm.trans thetaStep1_22165) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_22293 : thetaFold 1 22293 128 = 18501 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_22421 : thetaBlock 1 0 22421 = 4112478 :=
  thetaBlock_increment prefix1_22293 ((thetaFold_eq 1 22293 128).symm.trans thetaStep1_22293) rfl
end FactorialSeparation
