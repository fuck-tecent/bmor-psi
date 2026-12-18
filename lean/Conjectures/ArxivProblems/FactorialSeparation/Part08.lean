import Conjectures.ArxivProblems.FactorialSeparation.Part07

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4444 : thetaFold 0 4444 20 = 6202 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4464 : thetaBlock 0 0 4464 = 809517 :=
  thetaBlock_increment prefix0_4444 ((thetaFold_eq 0 4444 20).symm.trans thetaStep0_4444) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4463 : (∑ i ∈ Nat.primesLE 4463, approxBitsLo i) = 809517 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4463).trans prefix0_4464
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4464 : thetaFold 0 4464 97 = 15530 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4561 : thetaBlock 0 0 4561 = 825047 :=
  thetaBlock_increment prefix0_4464 ((thetaFold_eq 0 4464 97).symm.trans thetaStep0_4464) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4560 : (∑ i ∈ Nat.primesLE 4560, approxBitsLo i) = 825047 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4560).trans prefix0_4561
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4561 : thetaFold 0 4561 39 = 7778 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4600 : thetaBlock 0 0 4600 = 832825 :=
  thetaBlock_increment prefix0_4561 ((thetaFold_eq 0 4561 39).symm.trans thetaStep0_4561) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4599 : (∑ i ∈ Nat.primesLE 4599, approxBitsLo i) = 832825 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4599).trans prefix0_4600
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4600 : thetaFold 0 4600 128 = 23384 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4728 : thetaBlock 0 0 4728 = 856209 :=
  thetaBlock_increment prefix0_4600 ((thetaFold_eq 0 4600 128).symm.trans thetaStep0_4600) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4728 : thetaFold 0 4728 25 = 4684 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4753 : thetaBlock 0 0 4753 = 860893 :=
  thetaBlock_increment prefix0_4728 ((thetaFold_eq 0 4728 25).symm.trans thetaStep0_4728) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4752 : (∑ i ∈ Nat.primesLE 4752, approxBitsLo i) = 860893 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4752).trans prefix0_4753
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4753 : thetaFold 0 4753 8 = 1562 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4761 : thetaBlock 0 0 4761 = 862455 :=
  thetaBlock_increment prefix0_4753 ((thetaFold_eq 0 4753 8).symm.trans thetaStep0_4753) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4760 : (∑ i ∈ Nat.primesLE 4760, approxBitsLo i) = 862455 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4760).trans prefix0_4761
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4761 : thetaFold 0 4761 29 = 4692 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4790 : thetaBlock 0 0 4790 = 867147 :=
  thetaBlock_increment prefix0_4761 ((thetaFold_eq 0 4761 29).symm.trans thetaStep0_4761) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4789 : (∑ i ∈ Nat.primesLE 4789, approxBitsLo i) = 867147 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4789).trans prefix0_4790
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4790 : thetaFold 0 4790 126 = 18791 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4916 : thetaBlock 0 0 4916 = 885938 :=
  thetaBlock_increment prefix0_4790 ((thetaFold_eq 0 4790 126).symm.trans thetaStep0_4790) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4915 : (∑ i ∈ Nat.primesLE 4915, approxBitsLo i) = 885938 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4915).trans prefix0_4916
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4916 : thetaFold 0 4916 20 = 4708 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_4936 : thetaBlock 0 0 4936 = 890646 :=
  thetaBlock_increment prefix0_4916 ((thetaFold_eq 0 4916 20).symm.trans thetaStep0_4916) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_4935 : (∑ i ∈ Nat.primesLE 4935, approxBitsLo i) = 890646 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 4935).trans prefix0_4936
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_4936 : thetaFold 0 4936 128 = 28288 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5064 : thetaBlock 0 0 5064 = 918934 :=
  thetaBlock_increment prefix0_4936 ((thetaFold_eq 0 4936 128).symm.trans thetaStep0_4936) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5064 : thetaFold 0 5064 73 = 12602 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5137 : thetaBlock 0 0 5137 = 931536 :=
  thetaBlock_increment prefix0_5064 ((thetaFold_eq 0 5064 73).symm.trans thetaStep0_5064) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5136 : (∑ i ∈ Nat.primesLE 5136, approxBitsLo i) = 931536 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5136).trans prefix0_5137
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5137 : thetaFold 0 5137 128 = 20527 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5265 : thetaBlock 0 0 5265 = 952063 :=
  thetaBlock_increment prefix0_5137 ((thetaFold_eq 0 5137 128).symm.trans thetaStep0_5137) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5265 : thetaFold 0 5265 42 = 7908 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5307 : thetaBlock 0 0 5307 = 959971 :=
  thetaBlock_increment prefix0_5265 ((thetaFold_eq 0 5265 42).symm.trans thetaStep0_5265) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5306 : (∑ i ∈ Nat.primesLE 5306, approxBitsLo i) = 959971 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5306).trans prefix0_5307
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5307 : thetaFold 0 5307 11 = 1582 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5318 : thetaBlock 0 0 5318 = 961553 :=
  thetaBlock_increment prefix0_5307 ((thetaFold_eq 0 5307 11).symm.trans thetaStep0_5307) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5317 : (∑ i ∈ Nat.primesLE 5317, approxBitsLo i) = 961553 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5317).trans prefix0_5318
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5318 : thetaFold 0 5318 39 = 6338 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5357 : thetaBlock 0 0 5357 = 967891 :=
  thetaBlock_increment prefix0_5318 ((thetaFold_eq 0 5318 39).symm.trans thetaStep0_5318) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5356 : (∑ i ∈ Nat.primesLE 5356, approxBitsLo i) = 967891 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5356).trans prefix0_5357
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5357 : thetaFold 0 5357 20 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5377 : thetaBlock 0 0 5377 = 967891 :=
  thetaBlock_increment prefix0_5357 ((thetaFold_eq 0 5357 20).symm.trans thetaStep0_5357) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5376 : (∑ i ∈ Nat.primesLE 5376, approxBitsLo i) = 967891 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5376).trans prefix0_5377
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5377 : thetaFold 0 5377 128 = 30162 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5505 : thetaBlock 0 0 5505 = 998053 :=
  thetaBlock_increment prefix0_5377 ((thetaFold_eq 0 5377 128).symm.trans thetaStep0_5377) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5505 : thetaFold 0 5505 128 = 19093 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5633 : thetaBlock 0 0 5633 = 1017146 :=
  thetaBlock_increment prefix0_5505 ((thetaFold_eq 0 5505 128).symm.trans thetaStep0_5505) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5633 : thetaFold 0 5633 28 = 11158 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5661 : thetaBlock 0 0 5661 = 1028304 :=
  thetaBlock_increment prefix0_5633 ((thetaFold_eq 0 5633 28).symm.trans thetaStep0_5633) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5660 : (∑ i ∈ Nat.primesLE 5660, approxBitsLo i) = 1028304 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5660).trans prefix0_5661
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5661 : thetaFold 0 5661 128 = 20752 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5789 : thetaBlock 0 0 5789 = 1049056 :=
  thetaBlock_increment prefix0_5661 ((thetaFold_eq 0 5661 128).symm.trans thetaStep0_5661) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5789 : thetaFold 0 5789 6 = 1598 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5795 : thetaBlock 0 0 5795 = 1050654 :=
  thetaBlock_increment prefix0_5789 ((thetaFold_eq 0 5789 6).symm.trans thetaStep0_5789) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5794 : (∑ i ∈ Nat.primesLE 5794, approxBitsLo i) = 1050654 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5794).trans prefix0_5795
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5795 : thetaFold 0 5795 128 = 27214 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5923 : thetaBlock 0 0 5923 = 1077868 :=
  thetaBlock_increment prefix0_5795 ((thetaFold_eq 0 5795 128).symm.trans thetaStep0_5795) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5923 : thetaFold 0 5923 18 = 4812 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_5941 : thetaBlock 0 0 5941 = 1082680 :=
  thetaBlock_increment prefix0_5923 ((thetaFold_eq 0 5923 18).symm.trans thetaStep0_5923) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_5940 : (∑ i ∈ Nat.primesLE 5940, approxBitsLo i) = 1082680 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 5940).trans prefix0_5941
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_5941 : thetaFold 0 5941 63 = 4816 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6004 : thetaBlock 0 0 6004 = 1087496 :=
  thetaBlock_increment prefix0_5941 ((thetaFold_eq 0 5941 63).symm.trans thetaStep0_5941) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_6003 : (∑ i ∈ Nat.primesLE 6003, approxBitsLo i) = 1087496 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 6003).trans prefix0_6004
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6004 : thetaFold 0 6004 128 = 25715 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6132 : thetaBlock 0 0 6132 = 1113211 :=
  thetaBlock_increment prefix0_6004 ((thetaFold_eq 0 6004 128).symm.trans thetaStep0_6004) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6132 : thetaFold 0 6132 128 = 22555 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6260 : thetaBlock 0 0 6260 = 1135766 :=
  thetaBlock_increment prefix0_6132 ((thetaFold_eq 0 6132 128).symm.trans thetaStep0_6132) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6260 : thetaFold 0 6260 122 = 30685 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6382 : thetaBlock 0 0 6382 = 1166451 :=
  thetaBlock_increment prefix0_6260 ((thetaFold_eq 0 6260 122).symm.trans thetaStep0_6260) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_6381 : (∑ i ∈ Nat.primesLE 6381, approxBitsLo i) = 1166451 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 6381).trans prefix0_6382
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6382 : thetaFold 0 6382 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6386 : thetaBlock 0 0 6386 = 1166451 :=
  thetaBlock_increment prefix0_6382 ((thetaFold_eq 0 6382 4).symm.trans thetaStep0_6382) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_6385 : (∑ i ∈ Nat.primesLE 6385, approxBitsLo i) = 1166451 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 6385).trans prefix0_6386
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6386 : thetaFold 0 6386 128 = 16188 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6514 : thetaBlock 0 0 6514 = 1182639 :=
  thetaBlock_increment prefix0_6386 ((thetaFold_eq 0 6386 128).symm.trans thetaStep0_6386) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6514 : thetaFold 0 6514 128 = 22712 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6642 : thetaBlock 0 0 6642 = 1205351 :=
  thetaBlock_increment prefix0_6514 ((thetaFold_eq 0 6514 128).symm.trans thetaStep0_6514) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6642 : thetaFold 0 6642 54 = 11376 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6696 : thetaBlock 0 0 6696 = 1216727 :=
  thetaBlock_increment prefix0_6642 ((thetaFold_eq 0 6642 54).symm.trans thetaStep0_6642) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_6695 : (∑ i ∈ Nat.primesLE 6695, approxBitsLo i) = 1216727 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 6695).trans prefix0_6696
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6696 : thetaFold 0 6696 128 = 22787 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6824 : thetaBlock 0 0 6824 = 1239514 :=
  thetaBlock_increment prefix0_6696 ((thetaFold_eq 0 6696 128).symm.trans thetaStep0_6696) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6824 : thetaFold 0 6824 17 = 4890 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6841 : thetaBlock 0 0 6841 = 1244404 :=
  thetaBlock_increment prefix0_6824 ((thetaFold_eq 0 6824 17).symm.trans thetaStep0_6824) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_6840 : (∑ i ∈ Nat.primesLE 6840, approxBitsLo i) = 1244404 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 6840).trans prefix0_6841
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6841 : thetaFold 0 6841 128 = 24471 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_6969 : thetaBlock 0 0 6969 = 1268875 :=
  thetaBlock_increment prefix0_6841 ((thetaFold_eq 0 6841 128).symm.trans thetaStep0_6841) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_6969 : thetaFold 0 6969 121 = 22887 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7090 : thetaBlock 0 0 7090 = 1291762 :=
  thetaBlock_increment prefix0_6969 ((thetaFold_eq 0 6969 121).symm.trans thetaStep0_6969) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_7089 : (∑ i ∈ Nat.primesLE 7089, approxBitsLo i) = 1291762 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 7089).trans prefix0_7090
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7090 : thetaFold 0 7090 128 = 21297 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7218 : thetaBlock 0 0 7218 = 1313059 :=
  thetaBlock_increment prefix0_7090 ((thetaFold_eq 0 7090 128).symm.trans thetaStep0_7090) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7218 : thetaFold 0 7218 128 = 21335 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7346 : thetaBlock 0 0 7346 = 1334394 :=
  thetaBlock_increment prefix0_7218 ((thetaFold_eq 0 7218 128).symm.trans thetaStep0_7218) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7346 : thetaFold 0 7346 28 = 4930 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7374 : thetaBlock 0 0 7374 = 1339324 :=
  thetaBlock_increment prefix0_7346 ((thetaFold_eq 0 7346 28).symm.trans thetaStep0_7346) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_7373 : (∑ i ∈ Nat.primesLE 7373, approxBitsLo i) = 1339324 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 7373).trans prefix0_7374
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7374 : thetaFold 0 7374 128 = 19749 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7502 : thetaBlock 0 0 7502 = 1359073 :=
  thetaBlock_increment prefix0_7374 ((thetaFold_eq 0 7374 128).symm.trans thetaStep0_7374) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7502 : thetaFold 0 7502 128 = 29668 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7630 : thetaBlock 0 0 7630 = 1388741 :=
  thetaBlock_increment prefix0_7502 ((thetaFold_eq 0 7502 128).symm.trans thetaStep0_7502) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7630 : thetaFold 0 7630 128 = 26427 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7758 : thetaBlock 0 0 7758 = 1415168 :=
  thetaBlock_increment prefix0_7630 ((thetaFold_eq 0 7630 128).symm.trans thetaStep0_7630) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7758 : thetaFold 0 7758 128 = 21515 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7886 : thetaBlock 0 0 7886 = 1436683 :=
  thetaBlock_increment prefix0_7758 ((thetaFold_eq 0 7758 128).symm.trans thetaStep0_7758) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7886 : thetaFold 0 7886 35 = 4970 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7921 : thetaBlock 0 0 7921 = 1441653 :=
  thetaBlock_increment prefix0_7886 ((thetaFold_eq 0 7886 35).symm.trans thetaStep0_7886) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_7920 : (∑ i ∈ Nat.primesLE 7920, approxBitsLo i) = 1441653 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 7920).trans prefix0_7921
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7921 : thetaFold 0 7921 39 = 8288 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_7960 : thetaBlock 0 0 7960 = 1449941 :=
  thetaBlock_increment prefix0_7921 ((thetaFold_eq 0 7921 39).symm.trans thetaStep0_7921) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_7959 : (∑ i ∈ Nat.primesLE 7959, approxBitsLo i) = 1449941 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 7959).trans prefix0_7960
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_7960 : thetaFold 0 7960 128 = 18256 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8088 : thetaBlock 0 0 8088 = 1468197 :=
  thetaBlock_increment prefix0_7960 ((thetaFold_eq 0 7960 128).symm.trans thetaStep0_7960) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8088 : thetaFold 0 8088 128 = 21607 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8216 : thetaBlock 0 0 8216 = 1489804 :=
  thetaBlock_increment prefix0_8088 ((thetaFold_eq 0 8088 128).symm.trans thetaStep0_8088) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8216 : thetaFold 0 8216 128 = 26635 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8344 : thetaBlock 0 0 8344 = 1516439 :=
  thetaBlock_increment prefix0_8216 ((thetaFold_eq 0 8216 128).symm.trans thetaStep0_8216) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8344 : thetaFold 0 8344 128 = 23346 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8472 : thetaBlock 0 0 8472 = 1539785 :=
  thetaBlock_increment prefix0_8344 ((thetaFold_eq 0 8344 128).symm.trans thetaStep0_8344) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8472 : thetaFold 0 8472 128 = 20053 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8600 : thetaBlock 0 0 8600 = 1559838 :=
  thetaBlock_increment prefix0_8472 ((thetaFold_eq 0 8472 128).symm.trans thetaStep0_8472) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8600 : thetaFold 0 8600 92 = 18399 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8692 : thetaBlock 0 0 8692 = 1578237 :=
  thetaBlock_increment prefix0_8600 ((thetaFold_eq 0 8600 92).symm.trans thetaStep0_8600) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_8691 : (∑ i ∈ Nat.primesLE 8691, approxBitsLo i) = 1578237 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 8691).trans prefix0_8692
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8692 : thetaFold 0 8692 128 = 26801 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8820 : thetaBlock 0 0 8820 = 1605038 :=
  thetaBlock_increment prefix0_8692 ((thetaFold_eq 0 8692 128).symm.trans thetaStep0_8692) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8820 : thetaFold 0 8820 108 = 18447 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_8928 : thetaBlock 0 0 8928 = 1623485 :=
  thetaBlock_increment prefix0_8820 ((thetaFold_eq 0 8820 108).symm.trans thetaStep0_8820) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_8927 : (∑ i ∈ Nat.primesLE 8927, approxBitsLo i) = 1623485 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 8927).trans prefix0_8928
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_8928 : thetaFold 0 8928 128 = 26880 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9056 : thetaBlock 0 0 9056 = 1650365 :=
  thetaBlock_increment prefix0_8928 ((thetaFold_eq 0 8928 128).symm.trans thetaStep0_8928) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9056 : thetaFold 0 9056 128 = 21879 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9184 : thetaBlock 0 0 9184 = 1672244 :=
  thetaBlock_increment prefix0_9056 ((thetaFold_eq 0 9056 128).symm.trans thetaStep0_9056) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9184 : thetaFold 0 9184 128 = 23594 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9312 : thetaBlock 0 0 9312 = 1695838 :=
  thetaBlock_increment prefix0_9184 ((thetaFold_eq 0 9184 128).symm.trans thetaStep0_9184) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9312 : thetaFold 0 9312 128 = 30386 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9440 : thetaBlock 0 0 9440 = 1726224 :=
  thetaBlock_increment prefix0_9312 ((thetaFold_eq 0 9312 128).symm.trans thetaStep0_9312) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9440 : thetaFold 0 9440 128 = 21973 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9568 : thetaBlock 0 0 9568 = 1748197 :=
  thetaBlock_increment prefix0_9440 ((thetaFold_eq 0 9440 128).symm.trans thetaStep0_9440) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9568 : thetaFold 0 9568 11 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9579 : thetaBlock 0 0 9579 = 1748197 :=
  thetaBlock_increment prefix0_9568 ((thetaFold_eq 0 9568 11).symm.trans thetaStep0_9568) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_9578 : (∑ i ∈ Nat.primesLE 9578, approxBitsLo i) = 1748197 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 9578).trans prefix0_9579
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9579 : thetaFold 0 9579 128 = 23705 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9707 : thetaBlock 0 0 9707 = 1771902 :=
  thetaBlock_increment prefix0_9579 ((thetaFold_eq 0 9579 128).symm.trans thetaStep0_9579) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9707 : thetaFold 0 9707 128 = 27123 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9835 : thetaBlock 0 0 9835 = 1799025 :=
  thetaBlock_increment prefix0_9707 ((thetaFold_eq 0 9707 128).symm.trans thetaStep0_9707) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9835 : thetaFold 0 9835 128 = 23773 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_9963 : thetaBlock 0 0 9963 = 1822798 :=
  thetaBlock_increment prefix0_9835 ((thetaFold_eq 0 9835 128).symm.trans thetaStep0_9835) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_9963 : thetaFold 0 9963 128 = 17002 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10091 : thetaBlock 0 0 10091 = 1839800 :=
  thetaBlock_increment prefix0_9963 ((thetaFold_eq 0 9963 128).symm.trans thetaStep0_9963) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10091 : thetaFold 0 10091 128 = 27235 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10219 : thetaBlock 0 0 10219 = 1867035 :=
  thetaBlock_increment prefix0_10091 ((thetaFold_eq 0 10091 128).symm.trans thetaStep0_10091) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10219 : thetaFold 0 10219 128 = 28990 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10347 : thetaBlock 0 0 10347 = 1896025 :=
  thetaBlock_increment prefix0_10219 ((thetaFold_eq 0 10219 128).symm.trans thetaStep0_10219) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10347 : thetaFold 0 10347 128 = 18781 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10475 : thetaBlock 0 0 10475 = 1914806 :=
  thetaBlock_increment prefix0_10347 ((thetaFold_eq 0 10347 128).symm.trans thetaStep0_10347) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10475 : thetaFold 0 10475 128 = 20510 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10603 : thetaBlock 0 0 10603 = 1935316 :=
  thetaBlock_increment prefix0_10475 ((thetaFold_eq 0 10475 128).symm.trans thetaStep0_10475) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10603 : thetaFold 0 10603 32 = 6844 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10635 : thetaBlock 0 0 10635 = 1942160 :=
  thetaBlock_increment prefix0_10603 ((thetaFold_eq 0 10603 32).symm.trans thetaStep0_10603) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_10634 : (∑ i ∈ Nat.primesLE 10634, approxBitsLo i) = 1942160 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 10634).trans prefix0_10635
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10635 : thetaFold 0 10635 128 = 23977 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10763 : thetaBlock 0 0 10763 = 1966137 :=
  thetaBlock_increment prefix0_10635 ((thetaFold_eq 0 10635 128).symm.trans thetaStep0_10635) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10763 : thetaFold 0 10763 128 = 22293 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_10891 : thetaBlock 0 0 10891 = 1988430 :=
  thetaBlock_increment prefix0_10763 ((thetaFold_eq 0 10763 128).symm.trans thetaStep0_10763) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_10891 : thetaFold 0 10891 128 = 20599 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11019 : thetaBlock 0 0 11019 = 2009029 :=
  thetaBlock_increment prefix0_10891 ((thetaFold_eq 0 10891 128).symm.trans thetaStep0_10891) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11019 : thetaFold 0 11019 128 = 22341 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11147 : thetaBlock 0 0 11147 = 2031370 :=
  thetaBlock_increment prefix0_11019 ((thetaFold_eq 0 11019 128).symm.trans thetaStep0_11019) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11147 : thetaFold 0 11147 128 = 24088 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11275 : thetaBlock 0 0 11275 = 2055458 :=
  thetaBlock_increment prefix0_11147 ((thetaFold_eq 0 11147 128).symm.trans thetaStep0_11147) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11275 : thetaFold 0 11275 128 = 22395 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11403 : thetaBlock 0 0 11403 = 2077853 :=
  thetaBlock_increment prefix0_11275 ((thetaFold_eq 0 11275 128).symm.trans thetaStep0_11275) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11403 : thetaFold 0 11403 128 = 24146 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11531 : thetaBlock 0 0 11531 = 2101999 :=
  thetaBlock_increment prefix0_11403 ((thetaFold_eq 0 11403 128).symm.trans thetaStep0_11403) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11531 : thetaFold 0 11531 128 = 17268 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11659 : thetaBlock 0 0 11659 = 2119267 :=
  thetaBlock_increment prefix0_11531 ((thetaFold_eq 0 11531 128).symm.trans thetaStep0_11531) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11659 : thetaFold 0 11659 128 = 20753 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11787 : thetaBlock 0 0 11787 = 2140020 :=
  thetaBlock_increment prefix0_11659 ((thetaFold_eq 0 11659 128).symm.trans thetaStep0_11659) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11787 : thetaFold 0 11787 94 = 19043 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_11881 : thetaBlock 0 0 11881 = 2159063 :=
  thetaBlock_increment prefix0_11787 ((thetaFold_eq 0 11787 94).symm.trans thetaStep0_11787) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_11880 : (∑ i ∈ Nat.primesLE 11880, approxBitsLo i) = 2159063 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 11880).trans prefix0_11881
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_11881 : thetaFold 0 11881 128 = 27730 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12009 : thetaBlock 0 0 12009 = 2186793 :=
  thetaBlock_increment prefix0_11881 ((thetaFold_eq 0 11881 128).symm.trans thetaStep0_11881) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12009 : thetaFold 0 12009 128 = 22548 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12137 : thetaBlock 0 0 12137 = 2209341 :=
  thetaBlock_increment prefix0_12009 ((thetaFold_eq 0 12009 128).symm.trans thetaStep0_12009) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12137 : thetaFold 0 12137 128 = 24307 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12265 : thetaBlock 0 0 12265 = 2233648 :=
  thetaBlock_increment prefix0_12137 ((thetaFold_eq 0 12137 128).symm.trans thetaStep0_12137) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12265 : thetaFold 0 12265 128 = 22595 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12393 : thetaBlock 0 0 12393 = 2256243 :=
  thetaBlock_increment prefix0_12265 ((thetaFold_eq 0 12265 128).symm.trans thetaStep0_12265) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12393 : thetaFold 0 12393 128 = 27843 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12521 : thetaBlock 0 0 12521 = 2284086 :=
  thetaBlock_increment prefix0_12393 ((thetaFold_eq 0 12393 128).symm.trans thetaStep0_12393) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12521 : thetaFold 0 12521 128 = 27875 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12649 : thetaBlock 0 0 12649 = 2311961 :=
  thetaBlock_increment prefix0_12521 ((thetaFold_eq 0 12521 128).symm.trans thetaStep0_12521) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12649 : thetaFold 0 12649 128 = 20929 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12777 : thetaBlock 0 0 12777 = 2332890 :=
  thetaBlock_increment prefix0_12649 ((thetaFold_eq 0 12649 128).symm.trans thetaStep0_12649) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12777 : thetaFold 0 12777 128 = 20952 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_12905 : thetaBlock 0 0 12905 = 2353842 :=
  thetaBlock_increment prefix0_12777 ((thetaFold_eq 0 12777 128).symm.trans thetaStep0_12777) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_12905 : thetaFold 0 12905 128 = 27967 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_13033 : thetaBlock 0 0 13033 = 2381809 :=
  thetaBlock_increment prefix0_12905 ((thetaFold_eq 0 12905 128).symm.trans thetaStep0_12905) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_13033 : thetaFold 0 13033 128 = 24496 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_13161 : thetaBlock 0 0 13161 = 2406305 :=
  thetaBlock_increment prefix0_13033 ((thetaFold_eq 0 13033 128).symm.trans thetaStep0_13033) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_13161 : thetaFold 0 13161 128 = 21011 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_13289 : thetaBlock 0 0 13289 = 2427316 :=
  thetaBlock_increment prefix0_13161 ((thetaFold_eq 0 13161 128).symm.trans thetaStep0_13161) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_13289 : thetaFold 0 13289 103 = 17528 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_13392 : thetaBlock 0 0 13392 = 2444844 :=
  thetaBlock_increment prefix0_13289 ((thetaFold_eq 0 13289 103).symm.trans thetaStep0_13289) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_13391 : (∑ i ∈ Nat.primesLE 13391, approxBitsLo i) = 2444844 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 13391).trans prefix0_13392

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_0 : thetaBlock 1 0 0 = 0 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_0 : thetaFold 1 0 128 = 20712 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_128 : thetaBlock 1 0 128 = 20712 :=
  thetaBlock_increment prefix1_0 ((thetaFold_eq 1 0 128).symm.trans thetaStep1_0) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_128 : thetaFold 1 128 128 = 22231 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_256 : thetaBlock 1 0 256 = 42943 :=
  thetaBlock_increment prefix1_128 ((thetaFold_eq 1 128 128).symm.trans thetaStep1_128) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_256 : thetaFold 1 256 128 = 23415 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_384 : thetaBlock 1 0 384 = 66358 :=
  thetaBlock_increment prefix1_256 ((thetaFold_eq 1 256 128).symm.trans thetaStep1_256) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_384 : thetaFold 1 384 128 = 23699 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_512 : thetaBlock 1 0 512 = 90057 :=
  thetaBlock_increment prefix1_384 ((thetaFold_eq 1 384 128).symm.trans thetaStep1_384) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep1_512 : thetaFold 1 512 128 = 21166 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix1_640 : thetaBlock 1 0 640 = 111223 :=
  thetaBlock_increment prefix1_512 ((thetaFold_eq 1 512 128).symm.trans thetaStep1_512) rfl
end FactorialSeparation
