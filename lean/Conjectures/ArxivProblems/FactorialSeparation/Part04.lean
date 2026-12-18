import Conjectures.ArxivProblems.FactorialSeparation.Part03

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_768 : (∑ i ∈ Nat.primesLE 768, approxBitsLo i) = 135143 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 768).trans prefix0_769
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_769 : thetaFold 0 769 6 = 2453 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_775 : thetaBlock 0 0 775 = 137596 :=
  thetaBlock_increment prefix0_769 ((thetaFold_eq 0 769 6).symm.trans thetaStep0_769) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_774 : (∑ i ∈ Nat.primesLE 774, approxBitsLo i) = 137596 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 774).trans prefix0_775
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_775 : thetaFold 0 775 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_778 : thetaBlock 0 0 778 = 137596 :=
  thetaBlock_increment prefix0_775 ((thetaFold_eq 0 775 3).symm.trans thetaStep0_775) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_777 : (∑ i ∈ Nat.primesLE 777, approxBitsLo i) = 137596 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 777).trans prefix0_778
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_778 : thetaFold 0 778 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_783 : thetaBlock 0 0 783 = 137596 :=
  thetaBlock_increment prefix0_778 ((thetaFold_eq 0 778 5).symm.trans thetaStep0_778) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_782 : (∑ i ∈ Nat.primesLE 782, approxBitsLo i) = 137596 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 782).trans prefix0_783
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_783 : thetaFold 0 783 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_784 : thetaBlock 0 0 784 = 137596 :=
  thetaBlock_increment prefix0_783 ((thetaFold_eq 0 783 1).symm.trans thetaStep0_783) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_783 : (∑ i ∈ Nat.primesLE 783, approxBitsLo i) = 137596 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 783).trans prefix0_784
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_784 : thetaFold 0 784 7 = 1230 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_791 : thetaBlock 0 0 791 = 138826 :=
  thetaBlock_increment prefix0_784 ((thetaFold_eq 0 784 7).symm.trans thetaStep0_784) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_790 : (∑ i ∈ Nat.primesLE 790, approxBitsLo i) = 138826 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 790).trans prefix0_791
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_791 : thetaFold 0 791 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_792 : thetaBlock 0 0 792 = 138826 :=
  thetaBlock_increment prefix0_791 ((thetaFold_eq 0 791 1).symm.trans thetaStep0_791) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_791 : (∑ i ∈ Nat.primesLE 791, approxBitsLo i) = 138826 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 791).trans prefix0_792
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_792 : thetaFold 0 792 10 = 1233 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_802 : thetaBlock 0 0 802 = 140059 :=
  thetaBlock_increment prefix0_792 ((thetaFold_eq 0 792 10).symm.trans thetaStep0_792) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_801 : (∑ i ∈ Nat.primesLE 801, approxBitsLo i) = 140059 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 801).trans prefix0_802
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_802 : thetaFold 0 802 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_803 : thetaBlock 0 0 803 = 140059 :=
  thetaBlock_increment prefix0_802 ((thetaFold_eq 0 802 1).symm.trans thetaStep0_802) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_802 : (∑ i ∈ Nat.primesLE 802, approxBitsLo i) = 140059 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 802).trans prefix0_803
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_803 : thetaFold 0 803 9 = 2472 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_812 : thetaBlock 0 0 812 = 142531 :=
  thetaBlock_increment prefix0_803 ((thetaFold_eq 0 803 9).symm.trans thetaStep0_803) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_811 : (∑ i ∈ Nat.primesLE 811, approxBitsLo i) = 142531 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 811).trans prefix0_812
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_812 : thetaFold 0 812 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_814 : thetaBlock 0 0 814 = 142531 :=
  thetaBlock_increment prefix0_812 ((thetaFold_eq 0 812 2).symm.trans thetaStep0_812) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_813 : (∑ i ∈ Nat.primesLE 813, approxBitsLo i) = 142531 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 813).trans prefix0_814
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_814 : thetaFold 0 814 18 = 4955 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_832 : thetaBlock 0 0 832 = 147486 :=
  thetaBlock_increment prefix0_814 ((thetaFold_eq 0 814 18).symm.trans thetaStep0_814) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_831 : (∑ i ∈ Nat.primesLE 831, approxBitsLo i) = 147486 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 831).trans prefix0_832
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_832 : thetaFold 0 832 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_833 : thetaBlock 0 0 833 = 147486 :=
  thetaBlock_increment prefix0_832 ((thetaFold_eq 0 832 1).symm.trans thetaStep0_832) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_832 : (∑ i ∈ Nat.primesLE 832, approxBitsLo i) = 147486 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 832).trans prefix0_833
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_833 : thetaFold 0 833 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_834 : thetaBlock 0 0 834 = 147486 :=
  thetaBlock_increment prefix0_833 ((thetaFold_eq 0 833 1).symm.trans thetaStep0_833) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_833 : (∑ i ∈ Nat.primesLE 833, approxBitsLo i) = 147486 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 833).trans prefix0_834
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_834 : thetaFold 0 834 12 = 1242 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_846 : thetaBlock 0 0 846 = 148728 :=
  thetaBlock_increment prefix0_834 ((thetaFold_eq 0 834 12).symm.trans thetaStep0_834) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_845 : (∑ i ∈ Nat.primesLE 845, approxBitsLo i) = 148728 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 845).trans prefix0_846
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_846 : thetaFold 0 846 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_848 : thetaBlock 0 0 848 = 148728 :=
  thetaBlock_increment prefix0_846 ((thetaFold_eq 0 846 2).symm.trans thetaStep0_846) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_847 : (∑ i ∈ Nat.primesLE 847, approxBitsLo i) = 148728 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 847).trans prefix0_848
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_848 : thetaFold 0 848 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_850 : thetaBlock 0 0 850 = 148728 :=
  thetaBlock_increment prefix0_848 ((thetaFold_eq 0 848 2).symm.trans thetaStep0_848) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_849 : (∑ i ∈ Nat.primesLE 849, approxBitsLo i) = 148728 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 849).trans prefix0_850
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_850 : thetaFold 0 850 4 = 1246 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_854 : thetaBlock 0 0 854 = 149974 :=
  thetaBlock_increment prefix0_850 ((thetaFold_eq 0 850 4).symm.trans thetaStep0_850) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_853 : (∑ i ∈ Nat.primesLE 853, approxBitsLo i) = 149974 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 853).trans prefix0_854
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_854 : thetaFold 0 854 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_855 : thetaBlock 0 0 855 = 149974 :=
  thetaBlock_increment prefix0_854 ((thetaFold_eq 0 854 1).symm.trans thetaStep0_854) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_854 : (∑ i ∈ Nat.primesLE 854, approxBitsLo i) = 149974 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 854).trans prefix0_855
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_855 : thetaFold 0 855 6 = 2492 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_861 : thetaBlock 0 0 861 = 152466 :=
  thetaBlock_increment prefix0_855 ((thetaFold_eq 0 855 6).symm.trans thetaStep0_855) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_860 : (∑ i ∈ Nat.primesLE 860, approxBitsLo i) = 152466 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 860).trans prefix0_861
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_861 : thetaFold 0 861 3 = 1247 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_864 : thetaBlock 0 0 864 = 153713 :=
  thetaBlock_increment prefix0_861 ((thetaFold_eq 0 861 3).symm.trans thetaStep0_861) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_863 : (∑ i ∈ Nat.primesLE 863, approxBitsLo i) = 153713 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 863).trans prefix0_864
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_864 : thetaFold 0 864 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_869 : thetaBlock 0 0 869 = 153713 :=
  thetaBlock_increment prefix0_864 ((thetaFold_eq 0 864 5).symm.trans thetaStep0_864) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_868 : (∑ i ∈ Nat.primesLE 868, approxBitsLo i) = 153713 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 868).trans prefix0_869
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_869 : thetaFold 0 869 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_876 : thetaBlock 0 0 876 = 153713 :=
  thetaBlock_increment prefix0_869 ((thetaFold_eq 0 869 7).symm.trans thetaStep0_869) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_875 : (∑ i ∈ Nat.primesLE 875, approxBitsLo i) = 153713 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 875).trans prefix0_876
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_876 : thetaFold 0 876 3 = 1251 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_879 : thetaBlock 0 0 879 = 154964 :=
  thetaBlock_increment prefix0_876 ((thetaFold_eq 0 876 3).symm.trans thetaStep0_876) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_878 : (∑ i ∈ Nat.primesLE 878, approxBitsLo i) = 154964 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 878).trans prefix0_879
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_879 : thetaFold 0 879 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_881 : thetaBlock 0 0 881 = 154964 :=
  thetaBlock_increment prefix0_879 ((thetaFold_eq 0 879 2).symm.trans thetaStep0_879) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_880 : (∑ i ∈ Nat.primesLE 880, approxBitsLo i) = 154964 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 880).trans prefix0_881
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_881 : thetaFold 0 881 2 = 1252 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_883 : thetaBlock 0 0 883 = 156216 :=
  thetaBlock_increment prefix0_881 ((thetaFold_eq 0 881 2).symm.trans thetaStep0_881) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_882 : (∑ i ∈ Nat.primesLE 882, approxBitsLo i) = 156216 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 882).trans prefix0_883
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_883 : thetaFold 0 883 4 = 1252 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_887 : thetaBlock 0 0 887 = 157468 :=
  thetaBlock_increment prefix0_883 ((thetaFold_eq 0 883 4).symm.trans thetaStep0_883) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_886 : (∑ i ∈ Nat.primesLE 886, approxBitsLo i) = 157468 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 886).trans prefix0_887
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_887 : thetaFold 0 887 2 = 1252 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_889 : thetaBlock 0 0 889 = 158720 :=
  thetaBlock_increment prefix0_887 ((thetaFold_eq 0 887 2).symm.trans thetaStep0_887) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_888 : (∑ i ∈ Nat.primesLE 888, approxBitsLo i) = 158720 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 888).trans prefix0_889
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_889 : thetaFold 0 889 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_891 : thetaBlock 0 0 891 = 158720 :=
  thetaBlock_increment prefix0_889 ((thetaFold_eq 0 889 2).symm.trans thetaStep0_889) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_890 : (∑ i ∈ Nat.primesLE 890, approxBitsLo i) = 158720 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 890).trans prefix0_891
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_891 : thetaFold 0 891 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_896 : thetaBlock 0 0 896 = 158720 :=
  thetaBlock_increment prefix0_891 ((thetaFold_eq 0 891 5).symm.trans thetaStep0_891) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_895 : (∑ i ∈ Nat.primesLE 895, approxBitsLo i) = 158720 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 895).trans prefix0_896
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_896 : thetaFold 0 896 6 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_902 : thetaBlock 0 0 902 = 158720 :=
  thetaBlock_increment prefix0_896 ((thetaFold_eq 0 896 6).symm.trans thetaStep0_896) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_901 : (∑ i ∈ Nat.primesLE 901, approxBitsLo i) = 158720 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 901).trans prefix0_902
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_902 : thetaFold 0 902 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_904 : thetaBlock 0 0 904 = 158720 :=
  thetaBlock_increment prefix0_902 ((thetaFold_eq 0 902 2).symm.trans thetaStep0_902) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_903 : (∑ i ∈ Nat.primesLE 903, approxBitsLo i) = 158720 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 903).trans prefix0_904
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_904 : thetaFold 0 904 10 = 2513 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_914 : thetaBlock 0 0 914 = 161233 :=
  thetaBlock_increment prefix0_904 ((thetaFold_eq 0 904 10).symm.trans thetaStep0_904) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_913 : (∑ i ∈ Nat.primesLE 913, approxBitsLo i) = 161233 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 913).trans prefix0_914
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_914 : thetaFold 0 914 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_916 : thetaBlock 0 0 916 = 161233 :=
  thetaBlock_increment prefix0_914 ((thetaFold_eq 0 914 2).symm.trans thetaStep0_914) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_915 : (∑ i ∈ Nat.primesLE 915, approxBitsLo i) = 161233 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 915).trans prefix0_916
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_916 : thetaFold 0 916 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_918 : thetaBlock 0 0 918 = 161233 :=
  thetaBlock_increment prefix0_916 ((thetaFold_eq 0 916 2).symm.trans thetaStep0_916) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_917 : (∑ i ∈ Nat.primesLE 917, approxBitsLo i) = 161233 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 917).trans prefix0_918
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_918 : thetaFold 0 918 2 = 1259 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_920 : thetaBlock 0 0 920 = 162492 :=
  thetaBlock_increment prefix0_918 ((thetaFold_eq 0 918 2).symm.trans thetaStep0_918) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_919 : (∑ i ∈ Nat.primesLE 919, approxBitsLo i) = 162492 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 919).trans prefix0_920
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_920 : thetaFold 0 920 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_921 : thetaBlock 0 0 921 = 162492 :=
  thetaBlock_increment prefix0_920 ((thetaFold_eq 0 920 1).symm.trans thetaStep0_920) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_920 : (∑ i ∈ Nat.primesLE 920, approxBitsLo i) = 162492 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 920).trans prefix0_921
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_921 : thetaFold 0 921 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_926 : thetaBlock 0 0 926 = 162492 :=
  thetaBlock_increment prefix0_921 ((thetaFold_eq 0 921 5).symm.trans thetaStep0_921) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_925 : (∑ i ∈ Nat.primesLE 925, approxBitsLo i) = 162492 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 925).trans prefix0_926
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_926 : thetaFold 0 926 8 = 1261 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_934 : thetaBlock 0 0 934 = 163753 :=
  thetaBlock_increment prefix0_926 ((thetaFold_eq 0 926 8).symm.trans thetaStep0_926) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_933 : (∑ i ∈ Nat.primesLE 933, approxBitsLo i) = 163753 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 933).trans prefix0_934
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_934 : thetaFold 0 934 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_936 : thetaBlock 0 0 936 = 163753 :=
  thetaBlock_increment prefix0_934 ((thetaFold_eq 0 934 2).symm.trans thetaStep0_934) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_935 : (∑ i ∈ Nat.primesLE 935, approxBitsLo i) = 163753 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 935).trans prefix0_936
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_936 : thetaFold 0 936 9 = 2527 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_945 : thetaBlock 0 0 945 = 166280 :=
  thetaBlock_increment prefix0_936 ((thetaFold_eq 0 936 9).symm.trans thetaStep0_936) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_944 : (∑ i ∈ Nat.primesLE 944, approxBitsLo i) = 166280 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 944).trans prefix0_945
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_945 : thetaFold 0 945 6 = 1264 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_951 : thetaBlock 0 0 951 = 167544 :=
  thetaBlock_increment prefix0_945 ((thetaFold_eq 0 945 6).symm.trans thetaStep0_945) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_950 : (∑ i ∈ Nat.primesLE 950, approxBitsLo i) = 167544 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 950).trans prefix0_951
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_951 : thetaFold 0 951 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_953 : thetaBlock 0 0 953 = 167544 :=
  thetaBlock_increment prefix0_951 ((thetaFold_eq 0 951 2).symm.trans thetaStep0_951) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_952 : (∑ i ∈ Nat.primesLE 952, approxBitsLo i) = 167544 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 952).trans prefix0_953
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_953 : thetaFold 0 953 4 = 1266 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_957 : thetaBlock 0 0 957 = 168810 :=
  thetaBlock_increment prefix0_953 ((thetaFold_eq 0 953 4).symm.trans thetaStep0_953) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_956 : (∑ i ∈ Nat.primesLE 956, approxBitsLo i) = 168810 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 956).trans prefix0_957
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_957 : thetaFold 0 957 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_961 : thetaBlock 0 0 961 = 168810 :=
  thetaBlock_increment prefix0_957 ((thetaFold_eq 0 957 4).symm.trans thetaStep0_957) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_960 : (∑ i ∈ Nat.primesLE 960, approxBitsLo i) = 168810 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 960).trans prefix0_961
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_961 : thetaFold 0 961 7 = 1268 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_968 : thetaBlock 0 0 968 = 170078 :=
  thetaBlock_increment prefix0_961 ((thetaFold_eq 0 961 7).symm.trans thetaStep0_961) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_967 : (∑ i ∈ Nat.primesLE 967, approxBitsLo i) = 170078 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 967).trans prefix0_968
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_968 : thetaFold 0 968 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_970 : thetaBlock 0 0 970 = 170078 :=
  thetaBlock_increment prefix0_968 ((thetaFold_eq 0 968 2).symm.trans thetaStep0_968) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_969 : (∑ i ∈ Nat.primesLE 969, approxBitsLo i) = 170078 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 969).trans prefix0_970
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_970 : thetaFold 0 970 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_971 : thetaBlock 0 0 971 = 170078 :=
  thetaBlock_increment prefix0_970 ((thetaFold_eq 0 970 1).symm.trans thetaStep0_970) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_970 : (∑ i ∈ Nat.primesLE 970, approxBitsLo i) = 170078 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 970).trans prefix0_971
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_971 : thetaFold 0 971 10 = 2540 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_981 : thetaBlock 0 0 981 = 172618 :=
  thetaBlock_increment prefix0_971 ((thetaFold_eq 0 971 10).symm.trans thetaStep0_971) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_980 : (∑ i ∈ Nat.primesLE 980, approxBitsLo i) = 172618 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 980).trans prefix0_981
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_981 : thetaFold 0 981 7 = 1271 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_988 : thetaBlock 0 0 988 = 173889 :=
  thetaBlock_increment prefix0_981 ((thetaFold_eq 0 981 7).symm.trans thetaStep0_981) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_987 : (∑ i ∈ Nat.primesLE 987, approxBitsLo i) = 173889 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 987).trans prefix0_988
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_988 : thetaFold 0 988 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_989 : thetaBlock 0 0 989 = 173889 :=
  thetaBlock_increment prefix0_988 ((thetaFold_eq 0 988 1).symm.trans thetaStep0_988) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_988 : (∑ i ∈ Nat.primesLE 988, approxBitsLo i) = 173889 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 988).trans prefix0_989
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_989 : thetaFold 0 989 11 = 2547 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1000 : thetaBlock 0 0 1000 = 176436 :=
  thetaBlock_increment prefix0_989 ((thetaFold_eq 0 989 11).symm.trans thetaStep0_989) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_999 : (∑ i ∈ Nat.primesLE 999, approxBitsLo i) = 176436 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 999).trans prefix0_1000
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1000 : thetaFold 0 1000 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1001 : thetaBlock 0 0 1001 = 176436 :=
  thetaBlock_increment prefix0_1000 ((thetaFold_eq 0 1000 1).symm.trans thetaStep0_1000) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1000 : (∑ i ∈ Nat.primesLE 1000, approxBitsLo i) = 176436 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1000).trans prefix0_1001
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1001 : thetaFold 0 1001 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1004 : thetaBlock 0 0 1004 = 176436 :=
  thetaBlock_increment prefix0_1001 ((thetaFold_eq 0 1001 3).symm.trans thetaStep0_1001) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1003 : (∑ i ∈ Nat.primesLE 1003, approxBitsLo i) = 176436 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1003).trans prefix0_1004
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1004 : thetaFold 0 1004 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1007 : thetaBlock 0 0 1007 = 176436 :=
  thetaBlock_increment prefix0_1004 ((thetaFold_eq 0 1004 3).symm.trans thetaStep0_1004) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1006 : (∑ i ∈ Nat.primesLE 1006, approxBitsLo i) = 176436 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1006).trans prefix0_1007
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1007 : thetaFold 0 1007 7 = 2554 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1014 : thetaBlock 0 0 1014 = 178990 :=
  thetaBlock_increment prefix0_1007 ((thetaFold_eq 0 1007 7).symm.trans thetaStep0_1007) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1013 : (∑ i ∈ Nat.primesLE 1013, approxBitsLo i) = 178990 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1013).trans prefix0_1014
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1014 : thetaFold 0 1014 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1018 : thetaBlock 0 0 1018 = 178990 :=
  thetaBlock_increment prefix0_1014 ((thetaFold_eq 0 1014 4).symm.trans thetaStep0_1014) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1017 : (∑ i ∈ Nat.primesLE 1017, approxBitsLo i) = 178990 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1017).trans prefix0_1018
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1018 : thetaFold 0 1018 5 = 2557 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1023 : thetaBlock 0 0 1023 = 181547 :=
  thetaBlock_increment prefix0_1018 ((thetaFold_eq 0 1018 5).symm.trans thetaStep0_1018) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1022 : (∑ i ∈ Nat.primesLE 1022, approxBitsLo i) = 181547 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1022).trans prefix0_1023
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1023 : thetaFold 0 1023 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1028 : thetaBlock 0 0 1028 = 181547 :=
  thetaBlock_increment prefix0_1023 ((thetaFold_eq 0 1023 5).symm.trans thetaStep0_1023) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1027 : (∑ i ∈ Nat.primesLE 1027, approxBitsLo i) = 181547 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1027).trans prefix0_1028
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1028 : thetaFold 0 1028 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1031 : thetaBlock 0 0 1031 = 181547 :=
  thetaBlock_increment prefix0_1028 ((thetaFold_eq 0 1028 3).symm.trans thetaStep0_1028) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1030 : (∑ i ∈ Nat.primesLE 1030, approxBitsLo i) = 181547 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1030).trans prefix0_1031
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1031 : thetaFold 0 1031 6 = 2561 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1037 : thetaBlock 0 0 1037 = 184108 :=
  thetaBlock_increment prefix0_1031 ((thetaFold_eq 0 1031 6).symm.trans thetaStep0_1031) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1036 : (∑ i ∈ Nat.primesLE 1036, approxBitsLo i) = 184108 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1036).trans prefix0_1037
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1037 : thetaFold 0 1037 5 = 1281 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1042 : thetaBlock 0 0 1042 = 185389 :=
  thetaBlock_increment prefix0_1037 ((thetaFold_eq 0 1037 5).symm.trans thetaStep0_1037) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1041 : (∑ i ∈ Nat.primesLE 1041, approxBitsLo i) = 185389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1041).trans prefix0_1042
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1042 : thetaFold 0 1042 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1046 : thetaBlock 0 0 1046 = 185389 :=
  thetaBlock_increment prefix0_1042 ((thetaFold_eq 0 1042 4).symm.trans thetaStep0_1042) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1045 : (∑ i ∈ Nat.primesLE 1045, approxBitsLo i) = 185389 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1045).trans prefix0_1046
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1046 : thetaFold 0 1046 12 = 2568 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1058 : thetaBlock 0 0 1058 = 187957 :=
  thetaBlock_increment prefix0_1046 ((thetaFold_eq 0 1046 12).symm.trans thetaStep0_1046) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1057 : (∑ i ∈ Nat.primesLE 1057, approxBitsLo i) = 187957 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1057).trans prefix0_1058
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1058 : thetaFold 0 1058 11 = 2570 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1069 : thetaBlock 0 0 1069 = 190527 :=
  thetaBlock_increment prefix0_1058 ((thetaFold_eq 0 1058 11).symm.trans thetaStep0_1058) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1068 : (∑ i ∈ Nat.primesLE 1068, approxBitsLo i) = 190527 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1068).trans prefix0_1069
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1069 : thetaFold 0 1069 7 = 1287 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1076 : thetaBlock 0 0 1076 = 191814 :=
  thetaBlock_increment prefix0_1069 ((thetaFold_eq 0 1069 7).symm.trans thetaStep0_1069) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1075 : (∑ i ∈ Nat.primesLE 1075, approxBitsLo i) = 191814 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1075).trans prefix0_1076
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1076 : thetaFold 0 1076 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1077 : thetaBlock 0 0 1077 = 191814 :=
  thetaBlock_increment prefix0_1076 ((thetaFold_eq 0 1076 1).symm.trans thetaStep0_1076) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1076 : (∑ i ∈ Nat.primesLE 1076, approxBitsLo i) = 191814 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1076).trans prefix0_1077
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1077 : thetaFold 0 1077 8 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1085 : thetaBlock 0 0 1085 = 191814 :=
  thetaBlock_increment prefix0_1077 ((thetaFold_eq 0 1077 8).symm.trans thetaStep0_1077) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1084 : (∑ i ∈ Nat.primesLE 1084, approxBitsLo i) = 191814 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1084).trans prefix0_1085
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1085 : thetaFold 0 1085 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1087 : thetaBlock 0 0 1087 = 191814 :=
  thetaBlock_increment prefix0_1085 ((thetaFold_eq 0 1085 2).symm.trans thetaStep0_1085) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1086 : (∑ i ∈ Nat.primesLE 1086, approxBitsLo i) = 191814 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1086).trans prefix0_1087
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1087 : thetaFold 0 1087 10 = 3871 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1097 : thetaBlock 0 0 1097 = 195685 :=
  thetaBlock_increment prefix0_1087 ((thetaFold_eq 0 1087 10).symm.trans thetaStep0_1087) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1096 : (∑ i ∈ Nat.primesLE 1096, approxBitsLo i) = 195685 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1096).trans prefix0_1097
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1097 : thetaFold 0 1097 2 = 1292 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1099 : thetaBlock 0 0 1099 = 196977 :=
  thetaBlock_increment prefix0_1097 ((thetaFold_eq 0 1097 2).symm.trans thetaStep0_1097) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1098 : (∑ i ∈ Nat.primesLE 1098, approxBitsLo i) = 196977 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1098).trans prefix0_1099
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1099 : thetaFold 0 1099 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1103 : thetaBlock 0 0 1103 = 196977 :=
  thetaBlock_increment prefix0_1099 ((thetaFold_eq 0 1099 4).symm.trans thetaStep0_1099) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1102 : (∑ i ∈ Nat.primesLE 1102, approxBitsLo i) = 196977 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1102).trans prefix0_1103
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1103 : thetaFold 0 1103 3 = 1292 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1106 : thetaBlock 0 0 1106 = 198269 :=
  thetaBlock_increment prefix0_1103 ((thetaFold_eq 0 1103 3).symm.trans thetaStep0_1103) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1105 : (∑ i ∈ Nat.primesLE 1105, approxBitsLo i) = 198269 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1105).trans prefix0_1106
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1106 : thetaFold 0 1106 5 = 1293 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1111 : thetaBlock 0 0 1111 = 199562 :=
  thetaBlock_increment prefix0_1106 ((thetaFold_eq 0 1106 5).symm.trans thetaStep0_1106) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1110 : (∑ i ∈ Nat.primesLE 1110, approxBitsLo i) = 199562 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1110).trans prefix0_1111
end FactorialSeparation
